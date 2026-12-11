"""Explicit budget for  R(N) = sum_{p+q+m^2=N, p,q > sqrt x} log p log q eta(p/x) eta(q/x) psi(m/X)  > 0.

Set-up (see the doc):  eta(t)=exp(-t^2/2), x = N/nu;  psi(t)=sin(pi t)^2, X = sqrt N;  delta0 = 8.
Major arcs M_{delta0,r0}: odd q <= r0 with |alpha-a/q| <= delta0 r0/(2qx); even q <= 2 r0 with <= delta0 r0/(qx).

R >= J*(C2 - tail) - E_compl - E_maj - E_min, with
  J      = x X j(nu)
  E_min  <= Sigma * [ g(r0) H(r0) + int_{r0}^{r1} g dH + g(r1)(1 - H(r1)) ]        Helfgott Prop 13.1.2
           H(r) = (log(r+1) + 2.0532)/(log sqrt x + 0.6394)                         Helfgott Cor 12.2.5 / Sec 13.2
           g(r) = X/(2 sqrt r) + g_err                                               (our Lemma T1-T3)
           Sigma <= 1.01624 x (0.8862 (log x - 1) + 0.5) + 0.013 x                    (Rosser-Schoenfeld)
  E_maj  = sum_q phi(q) [ E_q (2 |S*|_q + E_q) * L1T_q  +  E_T(q) mu^2(q) x |eta|_2^2 / phi(q)^2 ]
           E_q = x e_S(q),  e_S(q) = 5.281e-22 sqrt q + (650400 + 112 sqrt q)/sqrt x + (3 sqrt x + 2 log q log x)/x
                                                                                     Helfgott Thm 7.1.x (Gaussian, Platt GRH)
           |S*|_q = mu^2(q) * 1.2533 x / phi(q);  L1T_q = (|G|/q)(X/N) Phi + 2 w_q E_T(q);  E_T(q) = 4.5 q^2 / X
"""
import numpy as np, sys
from math import log, sqrt, pi

C2 = 0.6601618158468696
Phi, cF = 1.91859, 0.30397
eta_hat_max, eta_L2sq = sqrt(pi / 2), sqrt(pi) / 2
delta0 = 8.0

def jnu(nu):
    from kernels import j
    return j(nu)

RMAX = 300000
# arithmetic tables up to 2*r0
phi = np.arange(RMAX + 1, dtype=np.int64); mu2 = np.ones(RMAX + 1, dtype=np.int64); mu2[0] = 0
for p in range(2, RMAX + 1):
    if phi[p] == p:                       # p prime
        phi[p::p] -= phi[p::p] // p
        mu2[p * p::p * p] = 0
def Gabs(q):  # |G(a,q)| for (a,q)=1
    if q % 2: return sqrt(q)
    if q % 4 == 2: return 0.0
    return sqrt(2 * q)

def tail_SS(r0):
    q = np.arange(r0 + 1, RMAX + 1); sel = (q % 2 == 1) & (mu2[q] == 1)
    part = float(np.sum(1.0 / phi[q[sel]].astype(float) ** 2))
    # beyond RMAX: sum_{q>Y} mu^2/phi^2 <= 2.6/Y (crude, generous)
    return part + 2.6 / RMAX

jnu_cache = {}
def budget(N, nu, r0, verbose=False):
    x = N / nu; X = sqrt(N); lx = log(x)
    J = x * X * jnu_cache[nu]
    SS = C2 - tail_SS(r0)
    # ---- minor arcs
    Sigma = 1.01624 * x * (eta_L2sq * (lx - 1) + 0.5) + 0.013 * x
    den = log(sqrt(x)) + 0.6394
    H = lambda r: (log(r + 1) + 2.0532) / den
    r1 = min(sqrt(x / 16) / 20000 - 1, ((sqrt(x) / 2) ** 0.6) / 2 - 1)
    trivial = r1 <= r0
    # g_err: balance Poisson error 4.5 Q1^2/X against Weyl 2*sqrt(16 X^2/Q1 + 12 X(1+log 4X) + 9X)
    best = None
    for Q1 in np.geomspace(10, 4 * X, 400):
        e1 = 4.5 * Q1 ** 2 / X
        e2 = 2 * sqrt(16 * X * X / Q1 + 12 * X * (1 + log(4 * X)) + 9 * X)
        # need also: for q in (r, Q1], X/(2 sqrt q) <= X/(2 sqrt r) fine; Weyl part must not exceed X/(2 sqrt r1) budget -> added as error
        val = max(e1, e2)
        if best is None or val < best[0]: best = (val, Q1)
    g_err, Q1 = best
    g = lambda r: X / (2 * sqrt(r)) + g_err
    if trivial: r1 = r0 + 1
    integral = (X / 2) * (2 / sqrt(r0) - 2 / sqrt(r1)) / den / 1.0 + g_err * (H(r1) - H(r0))
    Emin_triv = Sigma * g(r0)
    Emin = Emin_triv if trivial else min(Emin_triv, Sigma * (g(r0) * H(r0) + integral + g(r1) * (1 - H(r1))))
    # ---- major arcs
    sx = sqrt(x)
    Emaj = 0.0
    for q in range(1, 2 * r0 + 1):
        if q % 2 == 1 and q > r0: continue
        w = delta0 * r0 / ((2 if q % 2 else 1) * q * x)
        ET = 4.5 * q * q / X
        eS = 5.281e-22 * sqrt(q) + (650400 + 112 * sqrt(q)) / sx + (3 * sx + 2 * log(q + 1) * log(x)) / x
        Eq = x * eS
        Sst = mu2[q] * eta_hat_max * x / phi[q]
        L1T = (Gabs(q) / q) * (X / N) * Phi + 2 * w * ET
        Emaj += phi[q] * (Eq * (2 * Sst + Eq) * L1T + ET * mu2[q] * x * eta_L2sq / phi[q] ** 2)
    # completion of the singular integral (one-sided Gaussian: |eta_hat(d)| <= 1/(2 pi |d|) beyond the arc)
    Ecompl = 0.0
    for q in range(1, r0 + 1, 2):
        if mu2[q]:
            Lam = delta0 * r0 / (2 * q)                      # |delta| cut-off
            Ecompl += (x * X / 2) * 2 / (pi ** 2 * Lam) / phi[q] ** 2
    main = J * SS
    if verbose:
        print(f"N={N:.3e} nu={nu} r0={r0} r1={r1:.3e} Q1={Q1:.3e}")
        print(f"  main  J*SS       = {main/(x*X):.5f} xX   (j={jnu_cache[nu]:.4f}, SS>={SS:.6f})")
        print(f"  E_min            = {Emin/(x*X):.5f} xX   [Sigma/(x log x)={Sigma/(x*lx):.3f}, H(r0)={H(r0):.3f}, g_err*sqrt(r0)/X={g_err*sqrt(r0)/X:.2e}]")
        print(f"  E_maj            = {Emaj/(x*X):.5f} xX")
        print(f"  E_compl          = {Ecompl/(x*X):.2e} xX")
        print(f"  margin           = {(main-Emin-Emaj-Ecompl)/(x*X):.5f} xX")
    return main - Emin - Emaj - Ecompl

if __name__ == "__main__":
    import sys
    for nu in [1.25, 1.5, 1.75, 2.0]: jnu_cache[nu] = jnu(nu)
    rows = []
    for r0 in [20000, 50000, 99999, 150000]:
        for nu in [1.5, 1.75]:
            for e in np.arange(16, 41, 0.5):
                N = 10.0 ** e; x = N / nu; X = sqrt(N)
                rows.append((r0, nu, e, budget(N, nu, r0) / (x * X)))
    import collections
    best = collections.defaultdict(lambda: None)
    for r0, nu, e, m in rows:
        if m > 0 and (best[(r0, nu)] is None or e < best[(r0, nu)]):
            # require positivity from here on in the scanned range
            if all(mm > 0 for (rr, nn, ee, mm) in rows if rr == r0 and nn == nu and ee >= e): best[(r0, nu)] = e
    for k in sorted(best): print("r0=%6d nu=%.2f  margin>0 for all scanned N >= 10^%s" % (k[0], k[1], best[k]))
    print()
    for e in [19, 19.5, 20, 20.5, 21, 22, 25, 30, 36, 50, 100, 300, 1000]:
        N = 10.0 ** e
        print(f"N=1e{e}: margin/(xX) = {budget(N, 1.75, 150000)/((N/1.75)*sqrt(N)):.4f}")
    budget(10.0 ** 20.5, 1.75, 150000, verbose=True)
