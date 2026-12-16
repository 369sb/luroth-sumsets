import Init

/- H a b l h denotes intersection of a*A+b*B with [l,h].
   The theorem is conditional on the four stated geometric laws.
   All coefficients are integers; the only instantiated weights are positive. -/
set_option maxRecDepth 8000
set_option maxHeartbeats 20000000
namespace Luroth.Gaps

abbrev Hit := Int → Int → Int → Int → Prop

structure Laws (H : Hit) : Prop where
  hull : ∀ {a b l h}, 0 < a → 0 < b → H a b l h →
    22*a + 15*b ≤ 55*h ∧ l ≤ a+b
  first : ∀ {a b l h}, H a b l h →
    H a (2*b) (2*l-a) (2*h-a) ∨ H a (6*b) (6*l-2*a) (6*h-2*a)
  second : ∀ {a b l h}, H a b l h →
    H (2*a) b (2*l-b) (2*h-b) ∨ H (6*a) b (6*l-2*b) (6*h-2*b) ∨
    H (12*a) b (12*l-3*b) (12*h-3*b)
  cancel : ∀ {a b l h c d e f} (m : Int), 0 < m →
    c = m*a → d = m*b → m*l ≤ e → f ≤ m*h → H c d e f → H a b l h

def UGap (H : Hit) (k : Int) : Prop :=
  ¬ H (862000000*k) (1293000000*k)
    (1096000000*k - 25860) (1096000000*k - 24998)

def TGap (H : Hit) (k : Int) : Prop :=
  ¬ H (15516000000*k) (15516000000*k)
    (11107500000*k - 12930) (11107500000*k - 12499)

variable {H : Hit} (g : Laws H)
include g

theorem initial : UGap H 1 := by
  intro h0
  rcases g.second h0 with h1 | h1 | h1
  ·
    have bound := g.hull (by decide) (by decide) h1
    omega
  ·
    rcases g.first h1 with h2 | h2
    ·
      rcases g.first h2 with h3 | h3
      ·
        have bound := g.hull (by decide) (by decide) h3
        omega
      ·
        rcases g.second h3 with h4 | h4 | h4
        ·
          have bound := g.hull (by decide) (by decide) h4
          omega
        ·
          have bound := g.hull (by decide) (by decide) h4
          omega
        ·
          rcases g.first h4 with h5 | h5
          ·
            have bound := g.hull (by decide) (by decide) h5
            omega
          ·
            rcases g.second h5 with h6 | h6 | h6
            ·
              have bound := g.hull (by decide) (by decide) h6
              omega
            ·
              rcases g.first h6 with h7 | h7
              ·
                have bound := g.hull (by decide) (by decide) h7
                omega
              ·
                rcases g.second h7 with h8 | h8 | h8
                ·
                  have bound := g.hull (by decide) (by decide) h8
                  omega
                ·
                  rcases g.first h8 with h9 | h9
                  ·
                    have bound := g.hull (by decide) (by decide) h9
                    omega
                  ·
                    have bound := g.hull (by decide) (by decide) h9
                    omega
                ·
                  rcases g.first h8 with h9 | h9
                  ·
                    rcases g.first h9 with h10 | h10
                    ·
                      have bound := g.hull (by decide) (by decide) h10
                      omega
                    ·
                      have bound := g.hull (by decide) (by decide) h10
                      omega
                  ·
                    have bound := g.hull (by decide) (by decide) h9
                    omega
            ·
              rcases g.first h6 with h7 | h7
              ·
                have bound := g.hull (by decide) (by decide) h7
                omega
              ·
                have bound := g.hull (by decide) (by decide) h7
                omega
    ·
      have bound := g.hull (by decide) (by decide) h2
      omega
  ·
    rcases g.first h1 with h2 | h2
    ·
      rcases g.first h2 with h3 | h3
      ·
        rcases g.first h3 with h4 | h4
        ·
          have bound := g.hull (by decide) (by decide) h4
          omega
        ·
          rcases g.second h4 with h5 | h5 | h5
          ·
            have bound := g.hull (by decide) (by decide) h5
            omega
          ·
            have bound := g.hull (by decide) (by decide) h5
            omega
          ·
            rcases g.first h5 with h6 | h6
            ·
              have bound := g.hull (by decide) (by decide) h6
              omega
            ·
              have bound := g.hull (by decide) (by decide) h6
              omega
      ·
        have bound := g.hull (by decide) (by decide) h3
        omega
    ·
      have bound := g.hull (by decide) (by decide) h2
      omega

theorem advance {k : Int} (hk : 1 ≤ k) (prev : UGap H k) : UGap H (432*k) := by
  intro h0
  rcases g.second h0 with h1 | h1 | h1
  ·
    have bound := g.hull (by omega) (by omega) h1
    omega
  ·
    rcases g.first h1 with h2 | h2
    ·
      rcases g.first h2 with h3 | h3
      ·
        have bound := g.hull (by omega) (by omega) h3
        omega
      ·
        rcases g.second h3 with h4 | h4 | h4
        ·
          have bound := g.hull (by omega) (by omega) h4
          omega
        ·
          have bound := g.hull (by omega) (by omega) h4
          omega
        ·
          rcases g.first h4 with h5 | h5
          ·
            have bound := g.hull (by omega) (by omega) h5
            omega
          ·
            rcases g.second h5 with h6 | h6 | h6
            ·
              have bound := g.hull (by omega) (by omega) h6
              omega
            ·
              rcases g.first h6 with h7 | h7
              ·
                have bound := g.hull (by omega) (by omega) h7
                omega
              ·
                apply prev
                exact g.cancel 186624 (by decide) (by omega) (by omega) (by omega) (by omega) h7
            ·
              rcases g.first h6 with h7 | h7
              ·
                have bound := g.hull (by omega) (by omega) h7
                omega
              ·
                have bound := g.hull (by omega) (by omega) h7
                omega
    ·
      have bound := g.hull (by omega) (by omega) h2
      omega
  ·
    rcases g.first h1 with h2 | h2
    ·
      rcases g.first h2 with h3 | h3
      ·
        rcases g.first h3 with h4 | h4
        ·
          have bound := g.hull (by omega) (by omega) h4
          omega
        ·
          rcases g.second h4 with h5 | h5 | h5
          ·
            have bound := g.hull (by omega) (by omega) h5
            omega
          ·
            have bound := g.hull (by omega) (by omega) h5
            omega
          ·
            rcases g.first h5 with h6 | h6
            ·
              have bound := g.hull (by omega) (by omega) h6
              omega
            ·
              have bound := g.hull (by omega) (by omega) h6
              omega
      ·
        have bound := g.hull (by omega) (by omega) h3
        omega
    ·
      have bound := g.hull (by omega) (by omega) h2
      omega

theorem transport {k : Int} (hk : 1 ≤ k) (prev : UGap H k) : TGap H k := by
  intro h0
  rcases g.first h0 with h1 | h1
  ·
    have bound := g.hull (by omega) (by omega) h1
    omega
  ·
    rcases g.second h1 with h2 | h2 | h2
    ·
      have bound := g.hull (by omega) (by omega) h2
      omega
    ·
      have bound := g.hull (by omega) (by omega) h2
      omega
    ·
      rcases g.first h2 with h3 | h3
      ·
        have bound := g.hull (by omega) (by omega) h3
        omega
      ·
        rcases g.second h3 with h4 | h4 | h4
        ·
          apply prev
          exact g.cancel 432 (by decide) (by omega) (by omega) (by omega) (by omega) h4
        ·
          have bound := g.hull (by omega) (by omega) h4
          omega
        ·
          have bound := g.hull (by omega) (by omega) h4
          omega


theorem allGaps (n : Nat) :
    UGap H ((432:Int)^n) ∧ TGap H ((432:Int)^n) := by
  have aux : 1 ≤ (432:Int)^n ∧ UGap H ((432:Int)^n) := by
    induction n with
    | zero => exact ⟨by decide, initial g⟩
    | succ n ih =>
      rw [Int.pow_succ, Int.mul_comm]
      exact ⟨by have h := ih.1; omega, advance g ih.1 ih.2⟩
  exact ⟨aux.2, transport g aux.1 aux.2⟩

-- Each excluded interval is within 1 / (N+1) of its endpoint.
-- Express both distance bounds by cross multiplication.
theorem arbitraryPrecision (N : Nat) :
    ∃ n : Nat, UGap H ((432:Int)^n) ∧ TGap H ((432:Int)^n) ∧
      25860*(N+1) < 862000000*(432:Nat)^n ∧
      12930*(N+1) < 15516000000*(432:Nat)^n := by
  have h : N < (432:Nat)^N := Nat.lt_pow_self (by decide)
  exact ⟨N, (allGaps g N).1, (allGaps g N).2, by omega, by omega⟩

end Luroth.Gaps

namespace Luroth.Gaps
-- An infinite digit sequence. D and N evaluate a prefix at endpoint c/55
-- as N/(55*D). The recursion removes its leading digit.
abbrev StreamD := Nat → Int
def dropD (x : StreamD) : StreamD := fun i => x (i+1)
def legal (m : Int) (x : StreamD) := ∀ i, 2 ≤ x i ∧ x i ≤ m
def D : Nat → StreamD → Int
  | 0, _ => 1
  | i+1,x => (x 0*(x 0-1))*D i (dropD x)
def N (c : Int) : Nat → StreamD → Int
  | 0,_ => c
  | i+1,x => 55*(x 0-1)*D i (dropD x) + N c i (dropD x)

theorem tailLegal {m : Int} {x : StreamD} (hx : legal m x) :
    legal m (dropD x) := fun i => hx (i+1)

theorem posD (i : Nat) {m : Int} {x : StreamD} (hx : legal m x) :
    0 < D i x := by
  induction i generalizing x with
  | zero => exact Int.one_pos
  | succ i ih =>
    have h := hx 0
    rw [D]
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (ih (tailLegal hx))

def Test (a b l h dx dy xl xh yl yh : Int) : Prop :=
  a*xl*dy + b*yl*dx ≤ 55*h*dx*dy ∧
  55*l*dx*dy ≤ a*xh*dy + b*yh*dx

def matchesD (a b l h : Int) (x y : StreamD) :=
  ∀ i j, Test a b l h (D i x) (D j y)
    (N 22 i x) (N 55 i x) (N 15 j y) (N 55 j y)

def digitHit (a b l h : Int) :=
  ∃ x y, legal 3 x ∧ legal 4 y ∧ matchesD a b l h x y

theorem leftTest {a b l h dx dy xl xh yl yh q c : Int}
    (e : Test a b l h (q*dx) dy (55*c*dx+xl) (55*c*dx+xh) yl yh) :
    Test a (q*b) (q*l-c*a) (q*h-c*a) dx dy xl xh yl yh := by
  unfold Test at *
  grind

theorem rightTest {a b l h dx dy xl xh yl yh q c : Int}
    (e : Test a b l h dx (q*dy) xl xh (55*c*dy+yl) (55*c*dy+yh)) :
    Test (q*a) b (q*l-c*b) (q*h-c*b) dx dy xl xh yl yh := by
  unfold Test at *
  grind

theorem cancelTest {a b l h e f dx dy xl xh yl yh m : Int}
    (hm : 0<m) (hx : 0<dx) (hy : 0<dy) (el : m*l ≤ e) (fh : f ≤ m*h)
    (t : Test (m*a) (m*b) e f dx dy xl xh yl yh) :
    Test a b l h dx dy xl xh yl yh := by
  have hp : 0 ≤ 55*dx*dy := Int.le_of_lt (Int.mul_pos (Int.mul_pos (by decide) hx) hy)
  have t1 := Int.mul_le_mul_of_nonneg_right el hp
  have t2 := Int.mul_le_mul_of_nonneg_right fh hp
  unfold Test at *
  constructor
  · apply Int.le_of_mul_le_mul_left _ hm
    grind
  · apply Int.le_of_mul_le_mul_left _ hm
    grind

theorem digitLaws : Laws digitHit := by
  constructor
  · intro a b l h _ _ hyp
    obtain ⟨x,y,_,_,matchesXY⟩ := hyp
    have e := matchesXY 0 0
    simp only [Test,D,N,Int.mul_one] at e
    omega
  · intro a b l h hyp
    obtain ⟨x,y,hx,hy,w⟩ := hyp
    have f : digitHit a ((x 0*(x 0-1))*b)
        ((x 0*(x 0-1))*l-(x 0-1)*a) ((x 0*(x 0-1))*h-(x 0-1)*a) := by
      refine ⟨dropD x,y,tailLegal hx,hy,?_⟩
      intro i j
      have e := w (i+1) j
      rw [D,N,N] at e
      exact leftTest e
    have alt : x 0 = 2 ∨ x 0 = 3 := by have := hx 0; omega
    rcases alt with d|d
    · rw [d] at f; left; simpa using f
    · rw [d] at f; right; simpa using f
  · intro a b l h hyp
    obtain ⟨x,y,hx,hy,w⟩ := hyp
    have f : digitHit ((y 0*(y 0-1))*a) b
        ((y 0*(y 0-1))*l-(y 0-1)*b) ((y 0*(y 0-1))*h-(y 0-1)*b) := by
      refine ⟨x,dropD y,hx,tailLegal hy,?_⟩
      intro i j
      have e := w i (j+1)
      rw [D,N,N] at e
      exact rightTest e
    have alt : y 0 = 2 ∨ y 0 = 3 ∨ y 0 = 4 := by have := hy 0; omega
    rcases alt with d|d|d
    · rw [d] at f; left; simpa using f
    · rw [d] at f; right; left; simpa using f
    · rw [d] at f; right; right; simpa using f
  · intro a b l h c d e f m hm co do' el fh hyp
    subst c
    subst d
    obtain ⟨x,y,hx,hy,w⟩ := hyp
    exact ⟨x,y,hx,hy,fun i j => cancelTest hm (posD i hx) (posD j hy) el fh (w i j)⟩

theorem streamExclusions (n : Nat) :
    UGap digitHit ((432:Int)^n) ∧ TGap digitHit ((432:Int)^n) :=
  allGaps digitLaws n

theorem streamSharpness (N : Nat) :
    ∃ n : Nat, UGap digitHit ((432:Int)^n) ∧ TGap digitHit ((432:Int)^n) ∧
      25860*(N+1) < 862000000*(432:Nat)^n ∧
      12930*(N+1) < 15516000000*(432:Nat)^n :=
  arbitraryPrecision digitLaws N

end Luroth.Gaps

namespace Luroth.Gaps
def Sat (a b p : Int) (x y : StreamD) :=
  legal 3 x ∧ legal 4 y ∧ matchesD a b p p x y

variable {a b p : Int} {x y : StreamD}

theorem impossible (w : Sat a b p x y)
    (bad : 55*p < 22*a+15*b ∨ a+b < p) : False := by
  have h := w.2.2 0 0
  simp only [Test,D,N,Int.mul_one] at h
  omega

theorem splitX (w : Sat a b p x y) :
    (x 0 = 2 ∧ Sat a (2*b) (2*p-a) (dropD x) y) ∨
    (x 0 = 3 ∧ Sat a (6*b) (6*p-2*a) (dropD x) y) := by
  have f : Sat a ((x 0*(x 0-1))*b) ((x 0*(x 0-1))*p-(x 0-1)*a) (dropD x) y := by
    refine ⟨tailLegal w.1,w.2.1,?_⟩
    intro i j
    have e := w.2.2 (i+1) j
    rw [D,N,N] at e
    exact leftTest e
  have alt : x 0 = 2 ∨ x 0 = 3 := by have := w.1 0; omega
  rcases alt with d|d
  · rw [d] at f; exact Or.inl ⟨d,by simpa using f⟩
  · rw [d] at f; exact Or.inr ⟨d,by simpa using f⟩

theorem splitY (w : Sat a b p x y) :
    (y 0 = 2 ∧ Sat (2*a) b (2*p-b) x (dropD y)) ∨
    (y 0 = 3 ∧ Sat (6*a) b (6*p-2*b) x (dropD y)) ∨
    (y 0 = 4 ∧ Sat (12*a) b (12*p-3*b) x (dropD y)) := by
  have f : Sat ((y 0*(y 0-1))*a) b ((y 0*(y 0-1))*p-(y 0-1)*b) x (dropD y) := by
    refine ⟨w.1,tailLegal w.2.1,?_⟩
    intro i j
    have e := w.2.2 i (j+1)
    rw [D,N,N] at e
    exact rightTest e
  have alt : y 0 = 2 ∨ y 0 = 3 ∨ y 0 = 4 := by have := w.2.1 0; omega
  rcases alt with d|d|d
  · rw [d] at f; exact Or.inl ⟨d,by simpa using f⟩
  · rw [d] at f; exact Or.inr (Or.inl ⟨d,by simpa using f⟩)
  · rw [d] at f; exact Or.inr (Or.inr ⟨d,by simpa using f⟩)

theorem divideSat (m : Int) (hm : 0<m) (w : Sat (m*a) (m*b) (m*p) x y) :
    Sat a b p x y := by
  exact ⟨w.1,w.2.1,fun i j => cancelTest hm (posD i w.1) (posD j w.2.1)
    (Int.le_refl _) (Int.le_refl _) (w.2.2 i j)⟩

abbrev AtU := Sat 862 1293 1096
abbrev AtT := Sat 10344 10344 7405

theorem forceU (w0 : AtU x y) :
    x 0=2 ∧ x 1=3 ∧ x 2=3 ∧ x 3=3 ∧ y 0=3 ∧ y 1=4 ∧ y 2=3 ∧ AtU (fun i => x (i+4)) (fun i => y (i+3)) := by
  rcases splitY w0 with ⟨d0,w1⟩ | ⟨d0,w1⟩ | ⟨d0,w1⟩
  ·
    exact False.elim (impossible w1 (by decide))
  ·
    rcases splitX w1 with ⟨d1,w2⟩ | ⟨d1,w2⟩
    ·
      rcases splitX w2 with ⟨d2,w3⟩ | ⟨d2,w3⟩
      ·
        exact False.elim (impossible w3 (by decide))
      ·
        rcases splitY w3 with ⟨d3,w4⟩ | ⟨d3,w4⟩ | ⟨d3,w4⟩
        ·
          exact False.elim (impossible w4 (by decide))
        ·
          exact False.elim (impossible w4 (by decide))
        ·
          rcases splitX w4 with ⟨d4,w5⟩ | ⟨d4,w5⟩
          ·
            exact False.elim (impossible w5 (by decide))
          ·
            rcases splitY w5 with ⟨d5,w6⟩ | ⟨d5,w6⟩ | ⟨d5,w6⟩
            ·
              exact False.elim (impossible w6 (by decide))
            ·
              rcases splitX w6 with ⟨d6,w7⟩ | ⟨d6,w7⟩
              ·
                exact False.elim (impossible w7 (by decide))
              ·
                exact ⟨d1,d2,d4,d6,d0,d3,d5,divideSat 432 (by decide) w7⟩
            ·
              rcases splitX w6 with ⟨d6,w7⟩ | ⟨d6,w7⟩
              ·
                exact False.elim (impossible w7 (by decide))
              ·
                exact False.elim (impossible w7 (by decide))
    ·
      exact False.elim (impossible w2 (by decide))
  ·
    rcases splitX w1 with ⟨d1,w2⟩ | ⟨d1,w2⟩
    ·
      rcases splitX w2 with ⟨d2,w3⟩ | ⟨d2,w3⟩
      ·
        rcases splitX w3 with ⟨d3,w4⟩ | ⟨d3,w4⟩
        ·
          exact False.elim (impossible w4 (by decide))
        ·
          rcases splitY w4 with ⟨d4,w5⟩ | ⟨d4,w5⟩ | ⟨d4,w5⟩
          ·
            exact False.elim (impossible w5 (by decide))
          ·
            exact False.elim (impossible w5 (by decide))
          ·
            rcases splitX w5 with ⟨d5,w6⟩ | ⟨d5,w6⟩
            ·
              exact False.elim (impossible w6 (by decide))
            ·
              exact False.elim (impossible w6 (by decide))
      ·
        exact False.elim (impossible w3 (by decide))
    ·
      exact False.elim (impossible w2 (by decide))

theorem forceT (w0 : AtT x y) :
    x 0=3 ∧ x 1=3 ∧ y 0=4 ∧ y 1=2 ∧ AtU (fun i => x (i+2)) (fun i => y (i+2)) := by
  rcases splitX w0 with ⟨d0,w1⟩ | ⟨d0,w1⟩
  ·
    exact False.elim (impossible w1 (by decide))
  ·
    rcases splitY w1 with ⟨d1,w2⟩ | ⟨d1,w2⟩ | ⟨d1,w2⟩
    ·
      exact False.elim (impossible w2 (by decide))
    ·
      exact False.elim (impossible w2 (by decide))
    ·
      rcases splitX w2 with ⟨d2,w3⟩ | ⟨d2,w3⟩
      ·
        exact False.elim (impossible w3 (by decide))
      ·
        rcases splitY w3 with ⟨d3,w4⟩ | ⟨d3,w4⟩ | ⟨d3,w4⟩
        ·
          exact ⟨d0,d2,d1,d3,divideSat 288 (by decide) w4⟩
        ·
          exact False.elim (impossible w4 (by decide))
        ·
          exact False.elim (impossible w4 (by decide))

theorem uniqueU {z t : StreamD} (h : AtU x y) (g : AtU z t) :
    x=z ∧ y=t := by
  have agree (n : Nat) (a b c d : StreamD) (u : AtU a b) (v : AtU c d) :
      a n = c n ∧ b n = d n := by
    induction n using Nat.strongRecOn generalizing a b c d with
    | ind n ih =>
      obtain ⟨u0,u1,u2,u3,u4,u5,u6,ur⟩ := forceU u
      obtain ⟨v0,v1,v2,v3,v4,v5,v6,vr⟩ := forceU v
      constructor
      · by_cases e : n<4
        · have alt : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
          rcases alt with h0|h0|h0|h0 <;> subst n <;> omega
        have r := (ih (n-4) (by omega) _ _ _ _ ur vr).1
        simpa [Nat.sub_add_cancel (by omega : 4≤n)] using r
      · by_cases e : n<3
        · have alt : n=0 ∨ n=1 ∨ n=2 := by omega
          rcases alt with h0|h0|h0 <;> subst n <;> omega
        have r := (ih (n-3) (by omega) _ _ _ _ ur vr).2
        simpa [Nat.sub_add_cancel (by omega : 3≤n)] using r
  exact ⟨funext fun n => (agree n x y z t h g).1,funext fun n => (agree n x y z t h g).2⟩

theorem uniqueT {z t : StreamD} (h : AtT x y) (g : AtT z t) :
    x=z ∧ y=t := by
  obtain ⟨a,b,c,d,u⟩ := forceT h
  obtain ⟨e,f,i,j,v⟩ := forceT g
  obtain ⟨ex,ey⟩ := uniqueU u v
  constructor
  · funext n
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => exact b.trans f.symm
      | succ n => exact congrFun ex n
  · funext n
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => exact d.trans j.symm
      | succ n => exact congrFun ey n
end Luroth.Gaps

namespace Luroth.Gaps

-- A rational value is tracked by the exact remainders at denominator 10344.
def Track (c : Int) (x v : StreamD) :=
  ∀ n, c*10344 ≤ 55*v n ∧ v n ≤ 10344 ∧
    x n*(x n-1)*v n = (x n-1)*10344 + v (n+1)

theorem pointEnclosed {c m : Int} {x v : StreamD}
    (hx : legal m x) (t : Track c x v) (i : Nat) :
    10344*N c i x ≤ 55*v 0*D i x ∧ 55*v 0*D i x ≤ 10344*N 55 i x := by
  induction i generalizing x v with
  | zero =>
    have := t 0
    simp only [N,D,Int.mul_one]
    omega
  | succ i ih =>
    have tt : Track c (dropD x) (dropD v) := fun n => t (n+1)
    have u := ih (tailLegal hx) tt
    have eq := congrArg (fun z : Int => z * D i (dropD x)) (t 0).2.2
    have e : dropD v 0 = v 1 := rfl
    rw [e] at u
    simp only [N,D]
    grind

theorem pairSat {x y v w : StreamD} {a b p : Int}
    (hx : legal 3 x) (hy : legal 4 y)
    (tx : Track 22 x v) (ty : Track 15 y w)
    (ha : 0<a) (hb : 0<b) (eq : a*v 0+b*w 0=10344*p) : Sat a b p x y := by
  refine ⟨hx,hy,?_⟩
  intro i j
  obtain ⟨u,r⟩ := pointEnclosed hx tx i
  obtain ⟨z,s⟩ := pointEnclosed hy ty j
  have pa := Int.le_of_lt (Int.mul_pos ha (posD j hy))
  have pb := Int.le_of_lt (Int.mul_pos hb (posD i hx))
  have u1 := Int.mul_le_mul_of_nonneg_right u pa
  have r1 := Int.mul_le_mul_of_nonneg_right r pa
  have z1 := Int.mul_le_mul_of_nonneg_right z pb
  have s1 := Int.mul_le_mul_of_nonneg_right s pb
  have eq1 := congrArg (fun k : Int => k * D i x * D j y) eq
  unfold Test
  grind

def ux (n : Nat) : Int := if n%4=0 then 2 else 3
def uy (n : Nat) : Int := if n%3=1 then 4 else 3
def vx (n : Nat) : Int :=
  if n%4=0 then 7248 else if n%4=1 then 4152 else if n%4=2 then 4224 else 4656
def vy (n : Nat) : Int :=
  if n%3=0 then 3936 else if n%3=1 then 2928 else 4104

theorem lx : legal 3 ux := by intro i; unfold ux; split <;> decide
theorem ly : legal 4 uy := by intro i; unfold uy; split <;> decide
theorem trackX : Track 22 ux vx := by
  intro n
  have h : (n%4=0 ∧ (n+1)%4=1) ∨ (n%4=1 ∧ (n+1)%4=2) ∨
      (n%4=2 ∧ (n+1)%4=3) ∨ (n%4=3 ∧ (n+1)%4=0) := by omega
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp only [ux,vx,a,b] <;> decide
theorem trackY : Track 15 uy vy := by
  intro n
  have h : (n%3=0 ∧ (n+1)%3=1) ∨ (n%3=1 ∧ (n+1)%3=2) ∨
      (n%3=2 ∧ (n+1)%3=0) := by omega
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp only [uy,vy,a,b] <;> decide

def attach (a b : Int) (x : StreamD) : Nat → Int
  | 0 => a
  | 1 => b
  | n+2 => x n

def tx := attach 3 3 ux
def ty := attach 4 2 uy
theorem ltx : legal 3 tx := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | n+2 => exact lx n
theorem lty : legal 4 ty := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | n+2 => exact ly n
theorem trackTX : Track 22 tx (attach 4224 4656 vx) := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | n+2 => exact trackX n
theorem trackTY : Track 15 ty (attach 3181 7140 vy) := by
  intro i
  match i with
  | 0 => decide
  | 1 => decide
  | n+2 => exact trackY n

theorem atU_iff (x y : StreamD) : AtU x y ↔ x=ux ∧ y=uy := by
  have ex : AtU ux uy := pairSat lx ly trackX trackY (by decide) (by decide) (by decide)
  constructor
  · intro h; exact uniqueU h ex
  · rintro ⟨rfl,rfl⟩; exact ex

theorem atT_iff (x y : StreamD) : AtT x y ↔ x=tx ∧ y=ty := by
  have ex : AtT tx ty := pairSat ltx lty trackTX trackTY (by decide) (by decide) (by decide)
  constructor
  · intro h; exact uniqueT h ex
  · rintro ⟨rfl,rfl⟩; exact ex
end Luroth.Gaps

