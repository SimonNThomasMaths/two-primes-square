"""Calibration at small N of the smoothed circle-method set-up for N = p + q + m^2.

S(a) = sum_{sqrt x < p <= N} log p * eta(p/x) e(p a),  eta(t) = exp(-t^2/2),  x = N/nu
T(a) = sum_{m >= 1} psi(m/X) e(m^2 a),               psi(t) = sin(pi t)^2 on [0,1],  X = sqrt N
R    = int_0^1 S^2 T e(-N a) da  (weighted count of N = p + q + m^2)
Checks: (1) R against the prediction  SS(N) * J,  (2) minor-arc integral against the
Helfgott-style bound  Sigma * [ g(r0) H(r0) + int g dH ]  with the *measured* arc masses
and sups, (3) |S|^2 mass on arcs M_{delta0, r} against x*(log r + c).
"""
import numpy as np, math, sys
from math import log, sqrt, pi, gcd

N = int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 20
nu = 2.0; x = N / nu; X = sqrt(N); delta0 = 8.0
L = 1 << (int(math.ceil(math.log2(3 * N))) + 1)        # FFT length (exact for degree < L)

sieve = np.ones(N + 1, bool); sieve[:2] = False
for i in range(2, int(N ** .5) + 1):
    if sieve[i]: sieve[i * i::i] = False
n = np.arange(N + 1, dtype=float)
A = np.where(sieve & (n > sqrt(x)), np.log(np.maximum(n, 1)) * np.exp(-(n / x) ** 2 / 2), 0.0)
m = np.arange(1, int(X) + 1); psi = np.sin(pi * m / X) ** 2
Bm = np.zeros(N + 1); Bm[m * m] = psi

# exact weighted count
f = np.fft.rfft(A, 2 * (N + 1)); conv = np.fft.irfft(f * f, 2 * (N + 1))[:N + 1]
R_exact = float(np.sum(psi * conv[N - m * m]))

# singular series SS(N) = prod_{p>2} (1 + (N/p)/(p-1)^2)
def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
P = np.nonzero(sieve)[0]
SS = 1.0
for p in P[1:]:
    p = int(p); SS *= 1 + leg(N, p) / (p - 1) ** 2
# singular integral J = int int eta(u/x) eta(v/x) psi(sqrt(N-u-v)/X) / (2 sqrt(N-u-v)) du dv
# substitute w = N-u-v = s^2:  J = int_0^X psi(s/X) * K(N - s^2) ds,  K(y) = int_0^y eta(u/x)eta((y-u)/x) du
s = np.linspace(0, X, 4001)[1:-1]
def K(y):
    u = np.linspace(0, y, 2001); return np.trapezoid(np.exp(-(u / x) ** 2 / 2) * np.exp(-((y - u) / x) ** 2 / 2), u)
J = np.trapezoid(np.sin(pi * s / X) ** 2 * np.array([K(N - t * t) for t in s]), s)
print(f"N={N}  R_exact={R_exact:.4e}  SS*J={SS*J:.4e}  ratio={R_exact/(SS*J):.4f}  (SS={SS:.4f})")

# grid evaluation
alpha = np.arange(L) / L
Sg = np.fft.fft(A, L).conj()                    # sum A_n e(+n a) = conj(fft)
Tg = np.fft.fft(Bm, L).conj()
F = Sg ** 2 * Tg * np.exp(-2j * pi * N * alpha)
print("grid integral / R_exact =", float(np.real(F.sum() / L)) / R_exact)

def arcs_mask(r):
    """M_{delta0, r}: odd q <= r with |a - a/q| <= delta0 r/(2 q x); even q <= 2r with <= delta0 r/(q x)."""
    mask = np.zeros(L, bool)
    for q in range(1, 2 * int(r) + 1):
        if q % 2 == 1 and q > r: continue
        w = delta0 * r / ((2 if q % 2 else 1) * q * x)
        for a in range(0, q + 1):
            if gcd(a, q) != 1 and not (q == 1): continue
            lo = int(math.floor((a / q - w) * L)); hi = int(math.ceil((a / q + w) * L))
            idx = np.arange(lo, hi + 1) % L; mask[idx] = True
    return mask

absS2 = np.abs(Sg) ** 2; absT = np.abs(Tg)
Sigma = float(np.sum(A ** 2))
print(f"Sigma = sum a_n^2 = {Sigma:.4e}   x log N = {x*log(N):.4e}")
r0 = int(sys.argv[2]) if len(sys.argv) > 2 else 30
rs = sorted(set([r0] + [int(r0 * 1.5 ** k) for k in range(1, 14) if r0 * 1.5 ** k < X / 8]))
masses = []; sups = []
for r in rs:
    M = arcs_mask(r)
    masses.append(float(absS2[M].sum() / L))
    sups.append(float(absT[~M].max()))
    print(f"r={r:6d}  mass(M_r)/Sigma={masses[-1]/Sigma:.4f}  mass/(x(log r+1.33))={masses[-1]/(x*(log(r)+1.33)):.3f}"
          f"  sup_{{a not in M_r}}|T|*sqrt(r)/X={sups[-1]*sqrt(r)/X:.3f}")
M0 = arcs_mask(r0)
Imaj = complex(F[M0].sum() / L); Imin = complex(F[~M0].sum() / L)
print(f"r0={r0}:  Re I_major / R = {Imaj.real/R_exact:.4f}   |I_minor| / R = {abs(Imin)/R_exact:.4f}"
      f"   int_minor |S|^2|T| / R = {float((absS2*absT)[~M0].sum()/L)/R_exact:.4f}")
