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
