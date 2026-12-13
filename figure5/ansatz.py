"""Parameterized real circuit and exact gradient for Figure 5."""
import numpy as np
from numba import njit


def cnot_pairs(qubits, stage):
    for left in range(stage % 2, qubits - 1, 2):
        right = left + 1
        yield (left, right) if stage % 4 < 2 else (right, left)


def cnot_permutations(qubits):
    indices = np.arange(2**qubits)
    permutations = np.tile(indices, (4, 1))
    for stage in range(len(permutations)):
        for control, target in cnot_pairs(qubits, stage):
            permutations[stage] ^= ((indices >> control) & 1) << target
    return permutations


@njit
def hea_forward(angles, permutations):
    layer_count, site_count = angles.shape
    state = np.zeros(permutations.shape[1])
    state[0] = 1.0
    for layer in range(layer_count):
        for site in range(site_count):
            stride = 1 << site
            c = np.cos(angles[layer, site] / 2)
            s = np.sin(angles[layer, site] / 2)
            for block in range(0, state.size, 2 * stride):
                for i in range(block, block + stride):
                    j = i + stride
                    a, b = state[i], state[j]
                    state[i] = c * a - s * b
                    state[j] = s * a + c * b
        if layer + 1 < layer_count:
            state = state[permutations[layer % len(permutations)]]
    return state


@njit
def hea_loss(parameters, permutations, target, site_count):
    angles = parameters.reshape(-1, site_count)
    state = hea_forward(angles, permutations)
    overlap = target @ state
    residual = target - overlap * state
    loss = residual @ residual
    adjoint = -2 * overlap * residual
    gradient = np.empty_like(angles)

    # Undo the gates on both the state and adjoint, recovering the output
    # of each rotation as we pass it. This avoids saving all intermediate states.
    for layer in range(len(angles) - 1, -1, -1):
        if layer + 1 < len(angles):
            state = state[permutations[layer % len(permutations)]]
            adjoint = adjoint[permutations[layer % len(permutations)]]
        for site in range(site_count - 1, -1, -1):
            stride = 1 << site
            c = np.cos(angles[layer, site] / 2)
            s = np.sin(angles[layer, site] / 2)
            derivative = 0.0
            for block in range(0, state.size, 2 * stride):
                for i in range(block, block + stride):
                    j = i + stride
                    a, b = state[i], state[j]
                    left, right = adjoint[i], adjoint[j]
                    derivative += (right * a - left * b) / 2
                    state[i] = c * a + s * b
                    state[j] = -s * a + c * b
                    adjoint[i] = c * left + s * right
                    adjoint[j] = -s * left + c * right
            gradient[layer, site] = derivative
    return loss, gradient.ravel()


def product_angles(target, site_count):
    indices = np.arange(target.size)
    squared = target**2
    angles = []
    for site in range(site_count):
        one = (indices & (1 << site)) != 0
        angles.append(2 * np.arctan2(np.sqrt(squared[one].sum()),
                                    np.sqrt(squared[~one].sum())))
    return np.array(angles)
