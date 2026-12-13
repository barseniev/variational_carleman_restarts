"""Cascade coefficients, integration, and Carleman step selection."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigvalsh_tridiagonal
from scipy.optimize import brentq


def cascade_rates(size):
    index = np.arange(1, size + 1)
    weights = np.exp(-2.0 * (index - 1) / (size - 1))
    sources = 10.0 * weights / weights.sum()
    gamma = 0.10 * (1 + np.log(index) / np.log(size))
    beta = 0.10 * (1 + np.log(index[:-1] + 2) / np.log(size))
    delta = 0.05 * (1 + np.log(index[2:]) / np.log(size))
    np.testing.assert_allclose(sources.sum(), 10.0, atol=1e-12, rtol=0)
    return sources, gamma, beta, delta


def initial_profile(size):
    coordinate = np.arange(size) / size
    return (0.10 * 512 / size) * (1 + 0.25 * np.cos(2 * np.pi * coordinate)
                                   + 0.15 * np.sin(2 * np.pi * 7 * coordinate))


def horizon_constants(rates):
    sources, gamma, beta, delta = rates
    # The quadratic map acts on symmetric pair coordinates. Its Gram
    # matrix separates into two tridiagonal blocks by site parity.
    diagonal = beta**2
    diagonal[:-1] += delta**2
    second_diagonal = -beta[2:] * delta[:-1]
    largest = []
    for parity in (0, 1):
        block = diagonal[parity::2]
        last = len(block) - 1
        largest.append(eigvalsh_tridiagonal(block, second_diagonal[parity::2],
                                          select="i", select_range=(last, last))[0])
    quadratic_norm = np.sqrt(max(largest) / 2)

    # Largest eigenvalue of the symmetric augmented linear operator.
    source_square = (sources / 2)**2

    def secular(value):
        return value - np.sum(source_square / (value + gamma))

    mu = brentq(secular, 0, np.linalg.norm(sources) / 2, xtol=1e-14)
    return mu, quadratic_norm


def integrate(rhs, interval, initial, *, args=(), rtol=2e-12,
              atol=2e-14, evaluation_times=None, dense_output=False):
    solution = solve_ivp(rhs, interval, initial, args=args, method="DOP853",
                          rtol=rtol, atol=atol, t_eval=evaluation_times,
                          dense_output=dense_output)
    if not solution.success:
        raise RuntimeError(solution.message)
    return solution


def truncated_first_blocks(state, duration, evaluation_times, order, rates):
    sources, gamma, beta, delta = rates
    terms_at_zero = np.zeros((order, state.size))
    terms_at_zero[0] = state

    def rhs(_, flat_terms):
        terms = flat_terms.reshape(terms_at_zero.shape)
        derivatives = -gamma * terms
        derivatives[0] += sources
        for degree in range(1, order):
            pairs = np.sum(terms[:degree, :-1] * terms[degree - 1::-1, 1:], axis=0)
            derivatives[degree, :-1] -= beta * pairs
            derivatives[degree, 2:] += delta * pairs[:-1]
        return derivatives.ravel()

    solution = integrate(rhs, (0, duration), terms_at_zero.ravel(), evaluation_times=evaluation_times)
    return solution.y.T.reshape(-1, order, state.size).sum(axis=1)


def segment_end(t, state, mu, quadratic_norm):
    strength = quadratic_norm * np.hypot(1.0, np.linalg.norm(state))
    horizon = np.log1p(mu / strength) / mu
    end = min(20.0, t + 0.75 * horizon)
    duration = end - t
    rho = strength * np.expm1(mu * duration) / mu
    assert 0 < duration < horizon and 0 < rho < 1
    return end, horizon, rho
