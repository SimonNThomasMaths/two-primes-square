#!/usr/bin/env python3
"""Check that the definitions in Challenge.lean are copied verbatim into
Solution.lean and TwoPrimesSquare/Statement.lean.

The block compared runs from '/-! ## The statement -/' up to '/-! ## Advertised targets'
(Challenge) or the corresponding end marker in the other two files.
Exit code 0 on success, 1 on any difference.
"""
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
START = '/-! ## The statement -/'


def block(path: Path, end_marker: str) -> str:
    text = path.read_text(encoding='utf-8')
    i = text.index(START)
    j = text.index(end_marker, i)
    return text[i:j]


challenge = block(root / 'Challenge.lean', '/-! ## Advertised targets')
solution = block(root / 'Solution.lean', '/-! ## The three compared results -/')
statement = block(root / 'TwoPrimesSquare' / 'Statement.lean', 'end TwoPrimesSquare')

ok = True
for name, other in [('Solution.lean', solution), ('TwoPrimesSquare/Statement.lean', statement)]:
    if other != challenge:
        ok = False
        print(f'MISMATCH: {name} differs from Challenge.lean')
    else:
        print(f'ok: {name} matches Challenge.lean')
sys.exit(0 if ok else 1)
