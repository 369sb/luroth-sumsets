import Init

/- Quantitative phase bound for the rational decomposition algorithm.
 i,j are the excess denominator valuations above 3 and 1.
 u,v are v2(r)+4 and v3(r)+2. h counts possible remaining deficit doublings.
 Values are sampled before each table edge, excluding terminal maximum states. -/
namespace Budget
set_option maxHeartbeats 2000000

structure State where
  i : Nat
  j : Nat
  u : Nat
  v : Nat
  h : Nat

def Valid (L : Nat) (x : State) := x.u ≤ 6 ∧ x.v ≤ 4 ∧ x.h ≤ L
def active (x : State) := 0 < x.i ∨ 0 < x.j

def step (x y : State) : Prop :=
  (y.i=x.i-1 ∧ y.j=x.j ∧ y.u=x.u+1 ∧ y.v=x.v ∧ y.h+1=x.h) ∨
  (y.i=x.i ∧ y.j=x.j ∧ y.u+1=x.u ∧ y.v=x.v ∧ y.h=x.h) ∨
  (y.i=x.i-1 ∧ y.j=x.j-1 ∧ y.u=x.u+1 ∧ y.v=x.v+1) ∨
  (y.i=x.i ∧ y.j=x.j ∧ y.u<x.u ∧ y.v+1=x.v)

def high (x : State) := if x.j=0 then 0 else 2*x.j+x.v
def low (x : State) := 2*x.i+x.u+(if x.j=0 then 0 else 2*x.h)
def rank (L : Nat) (x : State) := high x*(2*L+2) + low x

theorem decrease {L : Nat} {x y : State} (a : active x) (b : Valid L y)
    (e : step x y) : rank L y < rank L x := by
  have separate : (high y = high x ∧ low y < low x) ∨
      (high y + 1 ≤ high x ∧ low y ≤ low x + (2*L+1)) := by
    unfold high low
    unfold active at a
    unfold Valid at b
    rcases e with e|e|e|e <;> split <;> split <;> omega
  unfold rank
  rcases separate with h|h
  · rw [h.1]; omega
  · have le := Nat.mul_le_mul_right (2*L+2) h.1
    rw [Nat.add_mul,Nat.one_mul] at le
    omega

inductive Run (L : Nat) : State → Nat → Prop where
  | stop (x : State) : Run L x 0
  | next {x y : State} {n : Nat} :
      active x → Valid L y → step x y → Run L y n → Run L x (n+1)

theorem length_le_rank {L n : Nat} {x : State} (r : Run L x n) : n ≤ rank L x := by
  induction r with
  | stop => omega
  | next a v s _ ih =>
    have := decrease a v s
    omega

theorem phaseBound {L n a b : Nat} {x : State} (r : Run L x n)
    (v : Valid L x) (i : x.i ≤ a) (j : x.j ≤ b) :
    n ≤ (2*b+4)*(2*L+2) + 2*a+6+2*L := by
  have le := length_le_rank r
  unfold Valid at v
  have u : high x ≤ 2*b+4 := by unfold high; split <;> omega
  have w := Nat.mul_le_mul_right (2*L+2) u
  unfold rank low at le
  split at le <;> omega

end Budget

namespace Budget

theorem pigeon (n M : Nat) (f : Nat → Nat)
    (bd : ∀ i, i<n → f i < M)
    (inj : ∀ i j, i<n → j<n → f i = f j → i=j) : n ≤ M := by
  induction n generalizing M f with
  | zero => omega
  | succ n ih =>
    let g := fun i => if f (i+1) < f 0 then f (i+1) else f (i+1)-1
    have top := bd 0 (by omega)
    have ne (i : Nat) (hi : i<n) : f (i+1) ≠ f 0 := by
      intro e
      have := inj (i+1) 0 (by omega) (by omega) e
      omega
    have small (i : Nat) (hi : i<n) : g i < M-1 := by
      have := bd (i+1) (by omega)
      have diff := ne i hi
      unfold g
      split <;> omega
    have unique (i j : Nat) (hi : i<n) (hj : j<n) (e : g i=g j) : i=j := by
      have ai := ne i hi
      have aj := ne j hj
      have eq : f (i+1) = f (j+1) := by
        unfold g at e
        split at e <;> split at e <;> omega
      have := inj (i+1) (j+1) (by omega) (by omega) eq
      omega
    have := ih (M-1) g small unique
    omega

-- Rows are numbered 0 through 27, z is the exact numerator on the 1/(24*m) grid.
def Grid (m n : Nat) (row z : Nat → Nat) : Prop :=
  (∀ i, i<n → row i < 28 ∧ z i ≤ 168*m) ∧
  (∀ i j, i<n → j<n → row i=row j → z i=z j → i=j)

theorem gridBound {m n : Nat} {row z : Nat → Nat} (h : Grid m n row z) :
    n ≤ 28*(168*m+1) := by
  let w := 168*m+1
  let f := fun i => row i*w+z i
  have lt (i j : Nat) (hi : i<n) (e : row i < row j) : f i < f j := by
    have le := Nat.mul_le_mul_right w (show row i+1 ≤ row j from e)
    rw [Nat.add_mul,Nat.one_mul] at le
    have a : z i < w := by have hz := (h.1 i hi).2; unfold w; omega
    unfold f
    omega
  apply pigeon n _ f
  · intro i hi
    have le := Nat.mul_le_mul_right w (show row i+1 ≤ 28 from (h.1 i hi).1)
    rw [Nat.add_mul,Nat.one_mul] at le
    have a : z i < w := by have hz := (h.1 i hi).2; unfold w; omega
    change row i*w+z i < 28*w
    omega
  · intro i j hi hj e
    have r : row i=row j := by
      by_cases a : row i<row j
      · have := lt i j hi a; omega
      by_cases b : row j<row i
      · have := lt j i hj b; omega
      omega
    unfold f at e
    rw [r] at e
    exact h.2 i j hi hj r (by omega)

theorem tableSteps {L n a b m t : Nat} {x : State} {row z : Nat → Nat}
    (r : Run L x n) (v : Valid L x) (i : x.i ≤ a) (j : x.j ≤ b)
    (g : Grid m t row z) :
    n+t ≤ (2*b+4)*(2*L+2)+2*a+6+2*L+28*(168*m+1) :=
  Nat.add_le_add (phaseBound r v i j) (gridBound g)
end Budget

