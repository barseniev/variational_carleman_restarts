"""Build the common cascade target grid and post-restart endpoint scorer."""
from pathlib import Path

import numpy as np
from figure5 import dynamics

ROOT = Path(__file__).resolve().parents[1]
SEED = 8971
TOMOGRAPHY_REPEATS = 8


def direct_rhs(_, state, rates):
    sources, decay, loss_rate, gain_rate = rates
    pairs = state[:-1] * state[1:]
    result = sources - decay * state
    result[:-1] -= loss_rate * pairs
    result[2:] += gain_rate * pairs[:-1]
    return result


def build_targets(size):
    rates = dynamics.cascade_rates(size)
    initial = dynamics.initial_profile(size)
    reference = dynamics.integrate(
        direct_rhs, (0.0, 20.0), initial, args=(rates,), dense_output=True
    ).sol
    mu, quadratic_norm = dynamics.horizon_constants(rates)
    truncate = dynamics.truncated_first_blocks
    times, states = [], []
    time, state = 0.0, initial
    while time < 20.0:
        end, _, _ = dynamics.segment_end(time, state, mu, quadratic_norm)
        duration = end - time
        state = truncate(state, duration, [duration], 5, rates)[-1]
        times.append(end)
        states.append(state)
        time = end

    targets = np.asarray(states)
    norms = np.linalg.norm(targets, axis=1)
    directions = targets / norms[:, None]
    assert np.all(directions >= 0)
    return initial, rates, reference, np.asarray(times), norms, directions


def make_scorer(data):
    _, rates, reference, times, norms, _ = data
    truncate = dynamics.truncated_first_blocks

    def score(index, direction):
        duration = times[index + 1] - times[index]
        # Same exact norm and positivity-based overall sign as Figure 5.
        sign = -1 if direction.sum() < 0 else 1
        restart = sign * norms[index] * direction / np.linalg.norm(direction)
        endpoint = truncate(restart, duration, [duration], 5, rates)[-1]
        exact = reference(times[index + 1])
        return np.linalg.norm(endpoint - exact) / np.linalg.norm(exact)

    return score


