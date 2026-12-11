"""Same budget as budget.py, but every term divided by x*X and computed from log N,
so it runs for any N (no overflow). Used to check positivity for all N >= N0."""
import numpy as np
from math import log, sqrt, pi, exp
from budget import C2, Phi, cF, eta_hat_max, eta_L2sq, delta0, phi, mu2, Gabs, tail_SS
from kernels import j as jfun

def ratio(lN, nu, r0, jnu):
    lx = lN - log(nu); lX = lN / 2
    inv_sqrt_x = exp(-lx / 2)
    SS = C2 - tail_SS(r0)
    main = jnu * SS
    # minor arcs
    Sig = 1.01624 * (eta_L2sq * (lx - 1) + 0.5) + 0.013                     # Sigma / x
    den = lx / 2 + 0.6394
    H = lambda r: (log(r + 1) + 2.0532) / den
    lr1 = min(lx / 2 - log(4) - log(20000), 0.6 * (lx / 2 - log(2)) - log(2))
    trivial = lr1 <= log(r0 + 1)
    # g_err / X: minimise over Q1 = X^t of max(4.5 Q1^2/X^2, 2 sqrt(16/Q1 + (12(1+log 4X)+9)/X))
    best = 1e9
    for t in np.linspace(0.05, 0.99, 400):
        lQ1 = t * lX
        e1 = 4.5 * exp(2 * lQ1 - 2 * lX)
        e2 = 2 * sqrt(16 * exp(-lQ1) + (12 * (1 + log(4) + lX) + 9) * exp(-lX))
        best = min(best, max(e1, e2))
    gerr = best
    g = lambda r: 1 / (2 * sqrt(r)) + gerr                                    # g / X
    Emin_triv = Sig * g(r0)
    if trivial:
        Emin = Emin_triv
    else:
        r1 = exp(lr1) - 1 if lr1 < 700 else float('inf')
        Hr1 = H(r1) if r1 != float('inf') else (lr1 + 2.0532) / den
        tail_int = (2 / sqrt(r0) - (2 / sqrt(r1) if r1 != float('inf') else 0)) / 2 / den
        jump = (1 / (2 * sqrt(r1)) if r1 != float('inf') else 0) + gerr
        Emin = min(Emin_triv, Sig * (g(r0) * H(r0) + tail_int + gerr * (Hr1 - H(r0)) + jump * (1 - Hr1)))
    # major arcs
    Emaj = 0.0
    for q in range(1, 2 * r0 + 1):
        if q % 2 == 1 and q > r0: continue
        ET_over_X = 4.5 * q * q * exp(-lN)                                     # E_T / X
        eS = 5.281e-22 * sqrt(q) + (650400 + 112 * sqrt(q)) * inv_sqrt_x + 3 * inv_sqrt_x + 2 * log(q + 1) * lx * exp(-lx)
        s = mu2[q] * eta_hat_max / phi[q]
        xL1T_over_X = (Gabs(q) / q) * Phi / nu + 4.5 * delta0 * r0 * q * exp(-lN) / (2 if q % 2 else 1)
        Emaj += phi[q] * (eS * (2 * s + eS) * xL1T_over_X + ET_over_X * mu2[q] * eta_L2sq / phi[q] ** 2)
    Ecompl = sum(1 / (pi ** 2 * (delta0 * r0 / (2 * q))) / phi[q] ** 2 for q in range(1, r0 + 1, 2) if mu2[q])
    return main, Emin, Emaj, Ecompl, main - Emin - Emaj - Ecompl

if __name__ == "__main__":
    nu, r0 = 1.75, 150000
    jnu = jfun(nu)
    print(f"nu={nu}, r0={r0}, j(nu)={jnu:.5f}")
    print(" log10 N |  main  |  E_min  |  E_maj   |  E_compl |  margin   (all / xX)")
    for e in [20.4, 20.5, 20.6, 21, 22, 24, 27, 30, 36, 50, 100, 300, 1000, 10**4, 10**6, 10**9]:
        m, a, b, c, mg = ratio(e * log(10), nu, r0, jnu)
        print(f" {e:>7} | {m:.4f} | {a:.5f} | {b:.2e} | {c:.1e} | {mg:+.5f}")
    # finer search for N0
    lo, hi = 20.0, 21.0
    for _ in range(30):
        mid = (lo + hi) / 2
        if ratio(mid * log(10), nu, r0, jnu)[-1] > 0: hi = mid
        else: lo = mid
    print(f"margin > 0 from log10 N = {hi:.4f}  (N0 ~ {10**hi:.3e})")
