"""Check that the Lean literals correspond to the human-readable table."""
from fractions import Fraction
from pathlib import Path
import re

here=Path(__file__).parent
lean=(here/'Finite.lean').read_text(encoding='utf-8')
paper=(here/'main.tex').read_text(encoding='ascii')
lines=(here/'certificate.txt').read_text().splitlines()
if len(lines)!=28 or re.search(r'\b(sorry|axiom|admit|native_decide)\b',lean):
    raise ValueError('unexpected table or placeholder')
for line in lines:
    i,r,a,b,*path=line.split()
    q=Fraction(r)
    definition=f'def row{i} : Row := ⟨{q.numerator}, {q.denominator}, {a}, {b}⟩'
    names=', '.join(f'{e[0].lower()}Img {e[1]} row{e[3:]}' for e in path)
    claim=f'theorem cover{i} : covers row{i} [{names}] = true := by decide'
    chain=',\\ '.join(t[0]+'_'+t[1]+'('+t[3:]+')' for t in path)
    tex=f'{i}&${r}$&{a}&{b}&${chain}$'
    if definition not in lean or claim not in lean or tex not in paper:
        raise ValueError(i)
print('28 table rows match in Lean, LaTeX and certificate.')
