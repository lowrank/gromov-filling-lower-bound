#!/usr/bin/env python3
"""Optional numerical examples for Theorem 1.1, using NumPy and SciPy.

This is a floating point diagnostic. It is independent of the exact checks.
"""
import numpy as np
from scipy.optimize import brentq


def test(probability, angles):
    """Compute B and H by direct summation over the pairs in an atomic law."""
    p = probability
    assert min(p) >= 0 and abs(sum(p)-1) < 2e-13
    assert abs(p @ np.exp(2j*angles)) < 2e-13
    sine = np.abs(np.sin(angles[None, :] - angles[:, None]))
    H = 1 - np.pi/2*(p @ sine @ p)
    B = np.pi/2*(p @ (sine**3) @ p) - 2/3
    assert -2e-13 <= H <= 1-np.pi/4+2e-13
    target = np.clip(H, 0, 1-np.pi/4)

    def gap(x):
        return 1-x/np.tan(x)-target if x else -target

    x = brentq(gap, 0, np.pi/4+1e-13, xtol=1e-15)
    F = 2*x/np.tan(x)/(3-np.tan(x)**2)-2/3 if x else 0
    assert B+2e-13 >= F and F+2e-13 >= 1.2*H*H
    return B-F


def run():
    errors = [test(np.ones(n)/n, np.arange(n)*np.pi/n) for n in range(2, 401)]
    print("Maximum absolute grid residual", max(map(abs, errors)))
    assert max(map(abs, errors)) < 2e-13
    rng = np.random.default_rng(163)
    residuals = []
    for _ in range(5000):
        n = rng.integers(4, 41)
        # The two orthonormal columns give a weighted sum of rank-one
        # projections equal to I/2 when each row is normalized.
        X = np.linalg.qr(rng.normal(size=(n, 2)))[0]
        p = np.sum(X*X, axis=1)/2
        t = np.arctan2(X[:, 0], X[:, 1])
        residuals.append(test(p, t))
    print("5000 random isotropic laws passed. Smallest residual", min(residuals))


if __name__ == "__main__":
    run()
