"""Minor-arc bound in the form proved in Lean (MinorArcs.lean, norm_Imin_le_explicit), over x X:

  log(4N) log 4 (sqrt(pi)/2) * (g_K + sum_{k=1}^K H(r_k) (g_{k-1} - g_k)) / X

with r_k = r0 * rho^k up to the largest level admissible for Helfgott's Cor. 12.2.5,
H(r) = (log 2r + 1.36)/(log 2Q' + 1.3325), Q' = sqrt(x/(2 delta0)), and the proved sup bound
(TBound/SupBound.lean, norm_T_le_off_major) g(r) = X/(2 sqrt r) + supErr(X, Q), Q = X^(7/10):

  supErr = max(E_A, E_B),
  E_A = pi Q (X+Q)/X + 4 pi Q (X+Q)^2/X^2 + 2 pi^2 Q^3/X^2,
  E_B = (1 + 2 pi) sqrt(9X + 16X^2/Q + (4X + 2X^2/Q)(1 + log(X^2/Q))).

The Lean target is <= 1/10. This script gives the sharp value (about 0.058 at N = 10^36).
The Lean proof (MinorArcs.lean, minor_arc_estimate) uses cruder, simpler choices
(Q = X^(2/3), grid ratio (41/40)^2 up to N^(1/4)) and proves 0.0805.
"""
from math import exp, log, pi, sqrt

nu, r0, d0 = 1.75, 150000, 8.0


def gerr_over_X(lX, theta=0.7):
    """supErr(X, X^theta) / X, computed in log space."""
    lQ = theta * lX
    u = exp(lQ - lX)
    eA = pi * u * (1 + u) + 4 * pi * u * (1 + u) ** 2 + 2 * pi ** 2 * u ** 3
    L = 2 * lX - lQ
    eB = (1 + 2 * pi) * sqrt(9 * exp(-lX) + 16 * exp(-lQ)
                             + (4 * exp(-lX) + 2 * exp(-lQ)) * (1 + L))
    return max(eA, eB)


def minor_bound(log10N, rho=1.05):
    lN = log10N * log(10)
    lx = lN - log(nu)
    lX = lN / 2
    mass_over_x = (lN + log(4)) * log(4) * sqrt(pi) / 2
    lQ = 0.5 * (lx - log(2 * d0))
    lr1 = min(lQ - log(20000), 0.6 * (log(2) + lQ) - log(2))
    H = lambda lr: (log(2) + lr + 1.36) / (log(2) + lQ + 1.3325)
    ge = gerr_over_X(lX)
    g = lambda lr: 0.5 * exp(-lr / 2) + ge
    K = int((lr1 - log(r0)) / log(rho))
    lrs = [log(r0) + k * log(rho) for k in range(K + 1)]
    s = g(lrs[-1]) + sum(H(lrs[k + 1]) * (g(lrs[k]) - g(lrs[k + 1])) for k in range(K))
    return mass_over_x * s


if __name__ == '__main__':
    for e in (36, 40, 50, 85, 100, 300, 1000, 10**4, 10**6):
        print(f'log10 N = {e:>7}:  bound / (x X) = {minor_bound(e):.4f}')
