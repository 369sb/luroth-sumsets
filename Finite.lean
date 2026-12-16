import Init

/- Finite calculations for the Luroth interval certificate.
   Endpoints are measured in units of 1/168. No Mathlib required. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Luroth

structure Row where
  p : Nat
  q : Nat
  l : Nat
  h : Nat

structure Piece where
  p : Nat
  q : Nat
  l : Nat
  h : Nat
  den : Nat

def aImg (d : Nat) (r : Row) : Piece :=
  let k := d*(d-1)
  -- If the child ratio is p/q, the parent ratio is p/(q*k).
  {p := r.p, q := r.q*k, l := 168*(d-1)+r.l, h := 168*(d-1)+r.h, den := k}

def bImg (d : Nat) (r : Row) : Piece :=
  let k := d*(d-1)
  {p := r.p*k, q := r.q, l := 168*r.p*(d-1)+r.l*r.q,
   h := 168*r.p*(d-1)+r.h*r.q, den := r.q}

def chain (r : Row) (x y : Nat) : List Piece -> Bool
  | [] => decide (r.h*y <= x)
  | t :: ts =>
    decide (t.den > 0) && decide (t.q > 0) &&
    decide (r.p*t.q = r.q*t.p) &&
    decide (t.l*y <= x*t.den) && decide (x*t.den < t.h*y) &&
    chain r t.h t.den ts

def covers (r : Row) (ps : List Piece) : Bool :=
  decide (0 < r.p) && decide (0 < r.q) && decide (r.l < r.h) && chain r r.l 1 ps

def row1 : Row := ⟨1, 8, 83, 105⟩
def row2 : Row := ⟨1, 6, 77, 112⟩
def row3 : Row := ⟨3, 16, 104, 107⟩
def row4 : Row := ⟨1, 4, 92, 126⟩
def row5 : Row := ⟨1, 3, 83, 224⟩
def row6 : Row := ⟨3, 8, 163, 231⟩
def row7 : Row := ⟨1, 2, 100, 126⟩
def row8 : Row := ⟨1, 2, 134, 252⟩
def row9 : Row := ⟨2, 3, 98, 280⟩
def row10 : Row := ⟨3, 4, 157, 294⟩
def row11 : Row := ⟨1, 1, 121, 336⟩
def row12 : Row := ⟨9, 8, 167, 170⟩
def row13 : Row := ⟨9, 8, 286, 310⟩
def row14 : Row := ⟨4, 3, 210, 392⟩
def row15 : Row := ⟨3, 2, 146, 168⟩
def row16 : Row := ⟨3, 2, 176, 210⟩
def row17 : Row := ⟨3, 2, 214, 420⟩
def row18 : Row := ⟨2, 1, 161, 504⟩
def row19 : Row := ⟨9, 4, 260, 359⟩
def row20 : Row := ⟨9, 4, 403, 452⟩
def row21 : Row := ⟨3, 1, 260, 420⟩
def row22 : Row := ⟨3, 1, 466, 672⟩
def row23 : Row := ⟨4, 1, 251, 840⟩
def row24 : Row := ⟨9, 2, 352, 546⟩
def row25 : Row := ⟨9, 2, 638, 737⟩
def row26 : Row := ⟨9, 2, 781, 830⟩
def row27 : Row := ⟨6, 1, 352, 378⟩
def row28 : Row := ⟨6, 1, 386, 672⟩

theorem cover1 : covers row1 [aImg 3 row10] = true := by decide
theorem cover2 : covers row2 [aImg 3 row11] = true := by decide
theorem cover3 : covers row3 [aImg 3 row13] = true := by decide
theorem cover4 : covers row4 [aImg 3 row17] = true := by decide
theorem cover5 : covers row5 [aImg 3 row18, aImg 2 row9] = true := by decide
theorem cover6 : covers row6 [aImg 2 row10] = true := by decide
theorem cover7 : covers row7 [aImg 3 row21] = true := by decide
theorem cover8 : covers row8 [bImg 2 row4, aImg 2 row11] = true := by decide
theorem cover9 : covers row9 [aImg 3 row23, bImg 2 row5] = true := by decide
theorem cover10 : covers row10 [aImg 2 row15, aImg 3 row25, aImg 2 row16, aImg 3 row26, aImg 2 row17] = true := by decide
theorem cover11 : covers row11 [aImg 3 row28, aImg 2 row18] = true := by decide
theorem cover12 : covers row12 [bImg 3 row3] = true := by decide
theorem cover13 : covers row13 [aImg 2 row20] = true := by decide
theorem cover14 : covers row14 [bImg 2 row9] = true := by decide
theorem cover15 : covers row15 [bImg 4 row1] = true := by decide
theorem cover16 : covers row16 [bImg 3 row4] = true := by decide
theorem cover17 : covers row17 [aImg 2 row21, bImg 2 row10] = true := by decide
theorem cover18 : covers row18 [bImg 4 row2, bImg 3 row5, bImg 2 row11] = true := by decide
theorem cover19 : covers row19 [aImg 2 row24, bImg 2 row12] = true := by decide
theorem cover20 : covers row20 [aImg 2 row25] = true := by decide
theorem cover21 : covers row21 [aImg 2 row27, bImg 3 row7, aImg 2 row28] = true := by decide
theorem cover22 : covers row22 [bImg 2 row17] = true := by decide
theorem cover23 : covers row23 [bImg 4 row5, bImg 3 row9, bImg 2 row18] = true := by decide
theorem cover24 : covers row24 [bImg 4 row6, bImg 3 row10] = true := by decide
theorem cover25 : covers row25 [bImg 2 row19] = true := by decide
theorem cover26 : covers row26 [bImg 2 row20] = true := by decide
theorem cover27 : covers row27 [bImg 4 row7] = true := by decide
theorem cover28 : covers row28 [bImg 4 row8, bImg 3 row11] = true := by decide

end Luroth
namespace Luroth

-- The represented set is (o + x*A + y*B)/s.
structure Box where
  o : Nat
  x : Nat
  y : Nat
  s : Nat

def splitA (b : Box) (d : Nat) : Box :=
  let k := d*(d-1)
  ⟨k*b.o+(d-1)*b.x, b.x, k*b.y, k*b.s⟩

def splitB (b : Box) (d : Nat) : Box :=
  let k := d*(d-1)
  ⟨k*b.o+(d-1)*b.y, k*b.x, b.y, k*b.s⟩

-- Window [lo/den, hi/den], closed at both ends.
structure Window where
  lo : Nat
  hi : Nat
  den : Nat

def meets (w : Window) (b : Box) : Bool :=
  decide ((55*b.o + 22*b.x + 15*b.y)*w.den <= 55*b.s*w.hi) &&
  decide (w.lo*b.s <= (b.o+b.x+b.y)*w.den)

def keep (w : Window) : List Box -> List Box
  | [] => []
  | b :: bs => if meets w b then b :: keep w bs else keep w bs

def joinBoxes : List Box -> List Box -> List Box
  | [], ys => ys
  | x :: xs, ys => x :: joinBoxes xs ys

def step (w : Window) (b : Box) : List Box :=
  let kids := if b.y <= b.x then [splitA b 2, splitA b 3]
              else [splitB b 2, splitB b 3, splitB b 4]
  keep w kids

def advance (w : Window) : List Box -> List Box
  | [] => []
  | b :: bs => joinBoxes (step w b) (advance w bs)

def scan (w : Window) : Nat -> List Box -> List Box
  | 0, bs => bs
  | n+1, bs => scan w n (advance w bs)

def single (p q a b : Nat) : List Box -> Bool
  | [t] => decide (t.s > 0) && decide (q*t.o = p*t.s) &&
           decide (a*t.x = t.s) && decide (b*t.y = t.s)
  | _ => false

def wt : Window := ⟨7405*1000-10344,7405*1000+10344,10344*1000⟩
def wu : Window := ⟨548*10000-431,548*10000+431,431*10000⟩
def wg : Window := ⟨548*1000000-30*431,548*1000000-29*431,431*1000000⟩
def startU : Box := ⟨0,2,3,2⟩

theorem isolatedPrefix :
    single 49 72 36 24 (scan wt 4 [⟨0,1,1,1⟩]) = true := by decide
theorem isolatedReturn :
    single 137 108 432 288 (scan wu 7 [startU]) = true := by decide
theorem noSurvivors :
    (scan wg 10 [startU]).isEmpty = true := by decide

end Luroth
