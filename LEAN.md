# Lean verification map

The Lean files use Init only. Each compiles independently. With a native Lean
installation, run python replay.py. The inventory flag prints hashes only.
The recorded checks use lean4-wasm 0.0.0 in Node, with local Windows path
adaptations to the JavaScript launcher. A native toolchain is not bundled.

## Arithmetic (Sections 6 to 8)

Counting.lean uses both digit alphabets embedded in {2,3,4}. Allowing digit
4 in either coordinate strengthens the lower bounds. A Code is a finite
prefix and a nonempty finite period. scale and offset recursively evaluate
a word as (offset + tail)/scale. num/den is the corresponding exact rational
after solving the period fixed point. SumEq expresses the cross-multiplied
identity for p/q = x + (r/s)y. Take (r,s) = (1,1) or (3,2).

* dyadicBound proves n <= 2 max(prefix lengths) + 1 at denominator 2^n.
* primePowerObstruction constructs nonnegative exponents for 2 and 6
  with the required congruence and upper bound by the longer period.
* periodBound and lengthBound quantify over every cutoff N and produce
  n>N with 4 times 5^n at most 25 times the squared length. The proof
  includes the lifting step, determinant estimate, and collinear case.
* exceptionalPrimes bounds any duplicate-free list of exceptional primes
  with period budget K by 4 K (K+1)^2. Setting K = floor(X^alpha) gives
  the estimate in Section 8. The asymptotic notation and the application
  of the prime number theorem are outside Lean.

## Upper bound (Section 6)

TableSteps.lean proves a bound for traces satisfying Run and Grid. Use
q=2^a 3^b m, gcd(m,6)=1 and L=floor(log2(336q)). State variables i,j
are current denominator valuations above 3,1 respectively (floored at zero).
The ratio coordinates u,v are v2(r)+4 and v3(r)+2. For a positive deficit
delta=1+r-z, set h=floor(log2(7/delta)). At zero deficit the algorithm stops.
An active step starts with i+j>0. The rank falls strictly on each such edge.
The remaining distinct table states are counted on the mesh 1/(24m).

The bound for n active steps and t subsequent grid steps is
n+t <= (2b+4)(2L+2)+2a+6+2L+28(168m+1).
Initial prefix removal and the proof that the rational algorithm always
satisfies these trace conditions are paper arguments. Run python audit_steps.py
to test the transition correspondence on concrete inputs. Examples are
not a formal refinement proof for the executable.

## Scope

The files do not yet prove the whole paper. In particular, the passage
from the finite table to containment of real intervals, the exact connected
component statements and the general construction of rational
decompositions have not been fully formalized. The finite table and the
arithmetic results should not be counted as a proof of these further claims.

## Infinite sequences and excluded intervals

Each digit function is defined on all natural-number positions. For a
legal sequence x, N(c,i,x)/(55 D(i,x)) is the value of its i-digit
prefix applied to the endpoint c/55. For the first coordinate c runs
from 22 to 55, and for the second it runs from 15 to 55. The function
matchesD requires the weighted sum of every pair of prefix intervals
to meet the specified closed window, expressed with integer arithmetic.
For positive coefficients the interval diameters tend to zero, since
each digit contracts by at least a factor of two. The equivalence of
this test with membership of the limiting real sum is a paper argument.

digitLaws proves the four laws of Gap.lean for this concrete infinite
sequence definition. streamExclusions and streamSharpness then have
no predicate or geometric laws left as inputs. Gap.lean is retained for
the history of the proof. Its source is included at the start of the
new proof. Do not import both files into one module.


## Endpoint uniqueness in digit coordinates

DigitEndpoints.lean contains the preceding gap proof and the endpoint
arguments. Sat a b p x y uses a singleton target p for a*x + b*y.
The integer equations are 862*x+1293*y=1096 at U and
10344*x+10344*y=7405 at T. Positions start at zero.

forceU forces the first four digits 2333 and first three digits 343
and returns the tails to the same equation. forceT forces 33 and 42
and passes to U. uniqueU uses strong induction on the digit position.
The Track relation uses rational remainders over denominator 10344.
pointEnclosed checks all prefix enclosures, so the prescribed pairs are
witnesses as well. Parentheses below denote infinite repetition.

| Statement | First stream | Second stream |
|---|---|---|
| atU_iff | (2333) | (343) |
| atT_iff | 33(2333) | 42(343) |

These are equivalences for the integer prefix semantics, with no
external predicate assumed. A formal bridge to Mathlib real limits
and connected components is not included.

## Reproduction

The native command is python replay.py. To use the same WebAssembly
distribution, obtain lean4-wasm-0.0.0.tgz from the npm package
lean4-wasm (version 0.0.0). Use Node 24 and Python 3.13. Run

    python wasm_replay.py /path/to/lean4-wasm-0.0.0.tgz

This script verifies SHA-512 before unpacking and does not use the
network. It adapts the JS filesystem and executable paths and loads
the Init library in memory. It does not patch the WebAssembly kernel.
The recorded runs took several minutes per file. The --prepare-only
option checks the bundle and prints runner hashes without running Lean.
