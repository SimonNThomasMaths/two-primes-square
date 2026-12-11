"""Numerical kernels for the explicit budget (psi(t) = sin(pi t)^2 on [0,1], eta(t) = exp(-t^2/2)).

F(lam)  = int_0^1 psi(s) e(lam s^2) ds          (T* on an arc = G(a,q)/q * X * F(beta N))
Phi     = int_R |F(lam)| dlam                     (L^1 of T* across an arc, in units (|G|/q) X / N)
cF      = sup_lam sqrt|lam| |F(lam)|              (tail decay constant)
j(nu)   = int_0^1 psi(s) k(nu (1 - s^2)) ds,  k(t) = int_0^t eta(u) eta(t-u) du   (J = x X j(nu))
"""
import numpy as np
from math import pi, sqrt, exp, erf

def F(lam, n=20001):
    s = np.linspace(0, 1, n)
    return np.trapezoid(np.sin(pi * s) ** 2 * np.exp(2j * pi * lam * s * s), s)

def Phi_and_cF():
    # |F| is even in lam. Integrate numerically to lam = 2000 (fine grid), then a tail bound.
    lams = np.concatenate([np.linspace(0, 50, 5001), np.linspace(50, 2000, 39001)[1:]])
    vals = np.array([abs(F(l, n=20001 if l < 200 else 120001)) for l in lams])
    Phi_half = np.trapezoid(vals, lams)
    cF = float(np.max(np.sqrt(np.abs(lams)) * vals))
    # tail: stationary phase at s=0 with psi(s) ~ pi^2 s^2 gives |F| <= C lam^{-3/2}; fit C from lam in [1000, 2000]
    C = float(np.max(vals[lams >= 1000] * lams[lams >= 1000] ** 1.5)) * 1.5   # 50% safety
    tail = 2 * C / sqrt(2000.0)
    return 2 * (Phi_half + tail), cF, C

def k(t):
    # int_0^t exp(-u^2/2 - (t-u)^2/2) du = exp(-t^2/4) * sqrt(pi) * erf(t/2)
    return exp(-t * t / 4) * sqrt(pi) * erf(t / 2)

def j(nu, n=20001):
    s = np.linspace(0, 1, n)
    return float(np.trapezoid(np.sin(pi * s) ** 2 * np.array([k(nu * (1 - t * t)) for t in s]), s))

if __name__ == "__main__":
    Phi, cF, C = Phi_and_cF()
    print(f"Phi = int|F| = {Phi:.5f}   cF = sup sqrt|lam||F| = {cF:.5f}   tail const C = {C:.4f}")
    for nu in [1.0, 1.5, 2.0, 2.5, 3.0, 4.0]:
        print(f"nu={nu}: j(nu)={j(nu):.5f}")
