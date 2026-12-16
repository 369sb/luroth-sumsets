# Connected components and rational decompositions in a sum of two bounded-digit Lüroth sets

Version 4 research draft, 16 December 2026. The updated main.pdf is compiled from
main.tex. Sections 6-8 concern digit complexity.
See LEAN.md for the verification supplement dated 17 December 2026. The paper is the original version 4 draft.

## Reproduce (run in this directory)

Python 3.13 was used. The first two commands use only the standard library.

    python verify.py
    python audit.py

The first command reads certificate.txt. Every line lists the row index,
weight, two endpoints in units of 1/168, and covering images (e.g. A3.10
means branch A3 applied to row 10). It checks the prescribed chains and
performs the window pruning of Section 3.

The second command reads main.tex directly, ignores the suggested chains,
and subdivides each interval at all possible image endpoints. It separately
enumerates all 36, 432 and 15552 prefix pairs from Section 4 and verifies
the two periodic decompositions. Keep the LaTeX table layout if rerunning
this parser.

For an optional solver check in a Python environment with z3-solver installed
(tested with 5.5.0.0), run

    python smt.py

Expected result: 33 counterexample queries UNSAT. The solver checks 28 real
interval covers, two forced prefix pairs, one forbidden interval, overlap
and fixed-point identities, and invariance of the windows. No floating-point
tolerance is used. The solver allows arbitrary real tails in the convex
hulls after each finite prefix.

The checks do not formalize compactness, convergence of the infinite
expansions, the passage from the finite certificate to set inclusion,
or the connection of the abstract gap laws to the real attractors. These are proved in the manuscript.
The checks were written in the same AI-assisted session and do not constitute
external peer review. Originality and authorship require review before submission.

Compile with tectonic main.tex or two passes of pdflatex main.tex.

## Lean coverage and limits

    lean Finite.lean
    python sync_table.py

Finite.lean uses Init only. It was checked locally with the lean4-wasm
0.0.0 package via Node 24.24.0, with the JS launcher adjusted for Windows
paths and in-memory files. lean-run.txt records a successful run (exit 0).
The 28 cover theorems verify chain inequalities and ratio labels.
The three other theorems check the final survivor lists via normalized
integer coordinates. They do not assert the intermediate counts or word
identities. The sync script compares all 28 rows across three files.
See LEAN.md for the additional digit-stream and arithmetic results and the limits of the checks.
A native Lean build has not been tested. The package contains no toolchain.


## Gap induction

    lean Gap.lean

Gap.lean is self-contained. Interpret H(a,b,l,h) as existence of x in A,
y in B with l <= a*x + b*y <= h. The theorem allGaps quantifies over
every such predicate satisfying Laws. These four premises are justified
on paper as follows.

* hull uses 2/5 <= x <= 1 and 3/11 <= y <= 1 for positive weights.
* first substitutes x = (d-1+x')/[d(d-1)] for d=2 or 3 and clears the
  denominator. second does the same for y with d=2,3,4.
* cancel divides both weights by a common positive integer and enlarges
  the resulting testing interval. The same x and y remain witnesses.

Dividing UGap by 862000000*k yields the gap below U at distances
[29,30]/(1000000*k). Dividing TGap by 15516000000*k gives the gap
below T at distances [29,30]/(36000000*k). The index k is 432^n.
This earlier Lean file proves the initial exclusion, the return and the transfer,
then uses induction for all n. It does not use the conclusion of any
specific gap as an assumption. DigitEndpoints.lean additionally instantiates these laws for infinite digit streams and proves uniqueness in that model.

## Constructing rational decompositions (Section 5)

    python decompose.py 17/19
    python decompose.py 548/431 --weighted
    python test_decompose.py

The output prefix(period) denotes an infinite digit sequence. The algorithm
chooses the first eligible edge and recomputes the two exact rational
values from their words. The test covers 1964 distinct target/weight pairs.
The O(q) estimate counts digit steps; large denominators may need significant
memory. No runtime or solver installation is included in the archive.

The theorem arbitraryPrecision uses n=N and N<432^N to place each
excluded interval within 1/(N+1) of the corresponding boundary.
gap-run.txt logs the successful check (exit 0) under the working filename
GapPlus.lean. The file is distributed unchanged under the name Gap.lean.


## Arithmetic results (Sections 6-8)

    python periods.py
    python test_periods.py

The meaning of length is the sum of the digit counts of both preperiods
and both nonempty periods. The construction now stops at the maximum of
a state by appending two all-2 tails. The length produced need not be optimal.
M(d) is a necessary congruence bound for a prime power d coprime to 6
dividing the reduced denominator. Do not apply it to a general composite
denominator as one factor could be supplied by each coordinate.

periods.py uses a dictionary search along successive square edges. Its
printed witnesses run through 5^16. test_periods.py checks the ten
published entries by independently enumerating every smaller square
and verifies 24 extra decompositions. No test certifies an infinite family.
Counting.lean proves the arithmetic lower bounds and finite counting estimate.
TableSteps.lean verifies the upper bound for the specified trace model. Author and prior-art review are pending.
