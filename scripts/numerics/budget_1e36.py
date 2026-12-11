"""Error budget for N >= 10^36, the range the Lean formalization needs.

Same budget as budget_ratio.py, with the Chebyshev constant as a parameter:
  1.01624  Rosser-Schoenfeld, theta(y) < 1.01624 y (not assumed in the Lean development);
  log 4    Mathlib's primorial bound, theta(y) <= y log 4 (proved in Mathlib).
All quantities are divided by x X.

Lean constants this must support (TwoPrimesSquare/Assembly.lean):
  major-arc error <= 1/100,  minor-arc error <= 1/10,  SS >= 3/5,  j(7/4) >= 1/4,
  so the final margin is 3/20 - 11/100 = 1/25 > 0.
"""
import inspect
import sys
from math import log
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import budget_ratio as br  # noqa: E402

src = inspect.getsource(br.ratio)
src = src.replace('def ratio(lN, nu, r0, jnu):', 'def ratio_c(lN, nu, r0, jnu, cth):')
src = src.replace('1.01624 *', 'cth *')
ns = dict(br.__dict__)
exec(src, ns)
ratio_c = ns['ratio_c']

if __name__ == '__main__':
    jnu = br.jfun(1.75)
    print(f'j(7/4) = {jnu:.5f}')
    print(' cth    | log10 N |  main  | E_min  | E_maj    | E_compl | margin | errors/main')
    for cth in (1.01624, log(4)):
        for e in (36, 40, 50, 85, 100, 300, 1000, 10**4, 10**6, 10**9):
            m, a, b, c, mg = ratio_c(e * log(10), 1.75, 150000, jnu, cth)
            print(f' {cth:.4f} | {e:>7} | {m:.4f} | {a:.4f} | {b:.2e} | {c:.1e} | {mg:+.4f} |'
                  f' {(a + b + c) / m:.3f}')
