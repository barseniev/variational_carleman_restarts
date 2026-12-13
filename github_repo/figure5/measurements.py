"""Parameter-shift and tomography measurements conditioned on first-block acceptance."""
import numpy as np


def infidelity(target, estimate):
    overlap = target @ estimate
    residual = target - overlap * estimate
    return float(np.clip(residual @ residual, 0.0, 1.0))



def make_protocol(prepared_state, site_count, min_probe_shots, tomography_prior_shots):
    """Create shot samplers for one system size and one probe budget."""
    max_updates = 180
    def parameter_shift_gradient(angles, active, batches, count_failures):
        gradient = np.empty(site_count)
        trial = angles.copy()
        for site, parameter in enumerate(range(active.start, active.stop)):
            plus_shots, minus_shots = batches[2 * site:2 * site + 2]
            trial[parameter] = angles[parameter] + np.pi / 2
            plus = count_failures(trial, plus_shots) / plus_shots
            trial[parameter] = angles[parameter] - np.pi / 2
            minus = count_failures(trial, minus_shots) / minus_shots
            trial[parameter] = angles[parameter]
            gradient[site] = (plus - minus) / 2
        return gradient


    def budgeted_fit(seed, shots, count_failures, rng):
        settings_per_update = 2 * site_count
        selection_shots = max(2, shots // 10)
        training_shots = shots - selection_shots
        updates = min(max_updates, training_shots // (settings_per_update * min_probe_shots))
        if updates < 1:
            raise ValueError("Increase the shot budget to fund all probes for one layer update.")
        probe_shots, remainder = divmod(training_shots, settings_per_update * updates)
        per_probe = np.full(settings_per_update * updates, probe_shots, dtype=int)
        per_probe[:remainder] += 1
        seed_shots = selection_shots // 2
        candidate_shots = selection_shots - seed_shots
        assert per_probe.sum() + seed_shots + candidate_shots == shots

        angles = seed.copy()
        tail_size = max(1, updates // 5)
        tail_sum = np.zeros_like(angles)
        layers = angles.size // site_count
        remaining_layers = []

        for step in range(updates):
            if step % 4 == 0:
                layer = layers - 1
            else:
                if not remaining_layers:
                    remaining_layers = list(rng.permutation(layers - 1))
                layer = remaining_layers.pop()
            active = slice(layer * site_count, (layer + 1) * site_count)
            gain = 0.60 / (1.0 + step / 120) ** 0.60
            start = settings_per_update * step
            batches = per_probe[start:start + settings_per_update]
            change = -gain * parameter_shift_gradient(angles, active, batches, count_failures)
            length = np.linalg.norm(change)
            if length > 0.10:
                change *= 0.10 / length
            angles[active] += change
            if step >= updates - tail_size:
                tail_sum += angles

        candidate = tail_sum / tail_size
        seed_failures = count_failures(seed, seed_shots)
        candidate_failures = count_failures(candidate, candidate_shots)
        accepted = candidate_failures * seed_shots < seed_failures * candidate_shots
        return (candidate if accepted else seed.copy()), updates


    def fit_checkpoint(target, shots, warm_angles, measurement_rng, layer_rng):
        # On a device, replace these sampled counts with the measured outcomes.
        used = 0

        def count_failures(angles, batch):
            nonlocal used
            used += batch
            loss = infidelity(target, prepared_state(angles))
            return int(measurement_rng.binomial(batch, loss))

        angles, updates = budgeted_fit(
            warm_angles, shots, count_failures, layer_rng
        )
        assert used == shots
        return prepared_state(angles), angles, updates


    def tomography_checkpoint(target, shots, prior, tomography_rng):
        probabilities = target**2
        counts = tomography_rng.multinomial(shots, probabilities / probabilities.sum())
        assert counts.sum() == shots
        updated_prior = (counts + tomography_prior_shots * prior) / (shots + tomography_prior_shots)

        return np.sqrt(updated_prior), updated_prior

    return fit_checkpoint, tomography_checkpoint
