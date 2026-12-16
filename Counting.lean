import Init
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace Period
def One (q x : Nat) := ∃ a, x = 1+q*a

theorem sub {q x : Nat} (h : One q x) : q ∣ x-1 := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a, by omega⟩

theorem onePow {q x : Nat} (h : One q x) (k : Nat) : One q (x^k) := by
  obtain ⟨a, rfl⟩ := h
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+a+b*(q*a), ?_⟩
    rw [Nat.pow_succ,hb]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    ac_rfl

theorem cp5 {b : Nat} (h : b%5 ≠ 0) : Nat.Coprime 5 b := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec]
  have e : b%5=1 ∨ b%5=2 ∨ b%5=3 ∨ b%5=4 := by omega
  rcases e with e|e|e|e <;> rw [e] <;> decide

theorem geom (a k : Nat) (ha : 5 ∣ a) :
    ∃ t, (1+a)^k = 1+a*(k+5*t) := by
  obtain ⟨u,rfl⟩ := ha
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+u*(k+5*t), ?_⟩
    rw [Nat.pow_succ,ht]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    ac_rfl

theorem fifth (a : Nat) (ha : 5 ∣ a) :
    ∃ t, (1+a)^5 = 1+5*a*(1+5*t) := by
  obtain ⟨b,rfl⟩ := ha
  refine ⟨2*b+10*b*b+25*b*b*b+25*b*b*b*b, ?_⟩
  grind

theorem lift5 (n a k : Nat) (ha : 5 ∣ a)
    (h : One (5^n) ((1+a)^k)) : 5^n ∣ a*k := by
  induction k using Nat.strongRecOn generalizing a with
  | ind k ih =>
    by_cases hk : k=0
    · rw [hk,Nat.mul_zero]; exact Nat.dvd_zero _
    by_cases d : 5 ∣ k
    · obtain ⟨b,rfl⟩ := d
      obtain ⟨t,ht⟩ := fifth a ha
      rw [Nat.pow_mul,ht] at h
      have hd := ih b (by omega) (5*a*(1+5*t)) (by exact ⟨a*(1+5*t),by ac_rfl⟩) h
      have hc := (cp5 (b:=1+5*t) (by omega)).pow_left n
      apply hc.dvd_of_dvd_mul_left
      rw [show (1+5*t)*(a*(5*b))=5*a*(1+5*t)*b by ac_rfl]
      exact hd
    · obtain ⟨t,ht⟩ := geom a k ha
      rw [ht] at h
      have hd := sub h
      rw [Nat.add_sub_cancel_left, Nat.mul_comm] at hd
      have hc := (cp5 (b:=k+5*t) (by omega)).pow_left n
      exact Nat.dvd_trans (hc.dvd_of_dvd_mul_left hd) (Nat.dvd_mul_right a k)

theorem order2 {n k : Nat} (h : One (5^(n+1)) (2^k)) :
    4*5^n ∣ k := by
  obtain ⟨a,ha⟩ := h
  have hk : 2^k%5=1 := by rw [ha,Nat.pow_succ,Nat.mul_comm (5^n), Nat.mul_assoc 5]; omega
  have e : 2^k%5=2^(k%4)%5 := by
    conv => lhs; rw [← Nat.mod_add_div k 4]
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod, Nat.pow_mod (2^4)]
    change (2^(k%4)%5 * (1^(k/4)%5))%5=_
    simp
  have h4 : k%4=0 := by
    rw [e] at hk
    have t : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
    rcases t with t|t|t|t
    · exact t
    all_goals rw [t] at hk; contradiction
  obtain ⟨b,hb⟩ := Nat.dvd_of_mod_eq_zero h4
  rw [hb,Nat.pow_mul] at ha
  have hd := lift5 (n+1) 15 b (by decide) ⟨a,ha⟩
  rw [Nat.pow_succ,Nat.mul_comm (5^n),show 15*b=5*(3*b) by omega] at hd
  have hb' := ((cp5 (b:=3) (by decide)).pow_left n).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) hd)
  obtain ⟨w,hw⟩ := hb'
  exact ⟨w,by rw [hb,hw]; ac_rfl⟩


def word (s t : Nat) := 2^s * 6^t

theorem cross {s t u v n : Nat}
    (h : One (5^(n+1)) (word s t)) (g : One (5^(n+1)) (word u v))
    (lt : u*t < s*v) : 4*5^n ≤ s*v := by
  have f := onePow h v
  have b := onePow g t
  unfold word at f b
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at f b
  rw [Nat.mul_comm v t] at b
  let d := s*v-u*t
  have he : s*v = d + u*t := by unfold d; omega
  rw [he,Nat.pow_add 2,Nat.mul_assoc] at f
  obtain ⟨i,hi⟩ := b
  obtain ⟨j,hj⟩ := f
  rw [hi,Nat.mul_add,Nat.mul_one] at hj
  have hd : 0 < 2^d := Nat.pow_pos (by decide)
  have hx : One (5^(n+1)) (2^d) := by
    refine ⟨j-2^d*i, ?_⟩
    rw [Nat.mul_sub,show 5^(n+1)*(2^d*i)=2^d*(5^(n+1)*i) by ac_rfl]
    omega
  have lo := Nat.le_of_dvd (show 0<d by unfold d; omega) (order2 hx)
  unfold d at lo
  omega

theorem transCross {a b s t u v : Nat} (p : 0<s+t)
    (f : a*t=s*b) (g : s*v=u*t) : a*v=u*b := by
  apply Nat.mul_left_cancel p
  rw [Nat.add_mul,Nat.add_mul]
  have h1 : s*(a*v)=s*(u*b) := by
    calc
      _ = a*(s*v) := by ac_rfl
      _ = a*(u*t) := by rw [g]
      _ = u*(a*t) := by ac_rfl
      _ = u*(s*b) := by rw [f]
      _ = _ := by ac_rfl
  have h2 : t*(a*v)=t*(u*b) := by
    calc
      _ = (a*t)*v := by ac_rfl
      _ = (s*b)*v := by rw [f]
      _ = (s*v)*b := by ac_rfl
      _ = (u*t)*b := by rw [g]
      _ = _ := by ac_rfl
  rw [h1,h2]

theorem wordPower {a b s t : Nat} (h : a*t=s*b) :
    word a b ^ (s+t) = word s t ^ (a+b) := by
  have f : a*(s+t)=s*(a+b) := by
    rw [Nat.mul_add,Nat.mul_add,h,Nat.mul_comm a s]
  have g : b*(s+t)=t*(a+b) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm b s,← h,Nat.mul_comm a t,Nat.mul_comm b t]
  unfold word
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,f,g]

def Small (n s t : Nat) : Prop :=
  0 < s+t ∧ One (5^n) (word s t) ∧ 25*(max s t * max s t) < 4*5^n

theorem parallel {n s t u v : Nat}
    (h : Small (n+1) s t) (g : Small (n+1+1) u v) : s*v=u*t := by
  have gg : One (5^(n+1)) (word u v) := by
    obtain ⟨a,ha⟩ := g.2.1
    exact ⟨5*a,by rw [ha,Nat.pow_succ 5 (n+1), Nat.mul_assoc]⟩
  let m := max (max s t) (max u v)
  have hm : m*m < 4*5^n := by
    have hs := h.2.2
    have hu := g.2.2
    rw [Nat.pow_succ 5 (n+1),Nat.pow_succ 5 n] at hu
    rw [Nat.pow_succ 5 n] at hs
    have em : m=max s t ∨ m=max u v := by unfold m; omega
    rcases em with e|e <;> rw [e] <;> omega
  have h1 := Nat.mul_le_mul (show s≤m by unfold m; omega) (show v≤m by unfold m; omega)
  have h2 := Nat.mul_le_mul (show u≤m by unfold m; omega) (show t≤m by unfold m; omega)
  by_cases e : u*t < s*v
  · have := cross h.2.1 gg e; omega
  by_cases e' : s*v < u*t
  · have := cross gg h.2.1 e'; omega
  omega


theorem largeVectors (N : Nat) :
    ∃ n : Nat, N < n ∧ ∀ s t : Nat, 0<s+t → One (5^n) (word s t) →
       4*5^n ≤ 25*(max s t * max s t) := by
  apply Classical.byContradiction
  intro bad
  have pick (i : Nat) : ∃ s t, Small (N+i+1) s t := by
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨N+i+1,by omega,?_⟩
    intro s t p w
    by_cases e : 25*(max s t * max s t) < 4*5^(N+i+1)
    · exact False.elim (no ⟨s,t,p,w,e⟩)
    omega
  obtain ⟨a,b,h0⟩ := pick 0
  have line (i : Nat) : ∃ s t, Small (N+i+1) s t ∧ a*t=s*b := by
    induction i with
    | zero => exact ⟨a,b,h0,rfl⟩
    | succ i ih =>
      obtain ⟨s,t,hs,e⟩ := ih
      obtain ⟨u,v,hu⟩ := pick (i+1)
      exact ⟨u,v,hu,transCross hs.1 e (parallel hs hu)⟩
  obtain ⟨w,hw⟩ := h0.2.1
  let c := 5^(N+0+1)*w
  have wc : word a b=1+c := hw
  have hc : 0<c := by
    have ea : a<2^a := Nat.lt_pow_self (by decide)
    have eb : b<6^b := Nat.lt_pow_self (by decide)
    have hl := Nat.mul_le_mul (show a+1 ≤ 2^a by omega) (show b+1 ≤ 6^b by omega)
    have eq : (a+1)*(b+1)=a*b+a+b+1 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]; omega
    have hab := h0.1
    unfold word at wc
    change (a+1)*(b+1) ≤ 2^a*6^b at hl
    omega
  have h5 : 5 ∣ c := by
    unfold c
    exact ⟨5^(N+0)*w,by rw [Nat.pow_succ]; ac_rfl⟩
  obtain ⟨s,t,hs,e⟩ := line (c*c)
  let n := N+c*c+1
  have ep := onePow hs.2.1 (a+b)
  rw [← wordPower e,wc] at ep
  have hd := lift5 n c (s+t) h5 ep
  have hp := Nat.le_of_dvd (Nat.mul_pos hc hs.1) hd
  have big : c*c < 5^n := by
    have hh : n < 5^n := Nat.lt_pow_self (by decide)
    have : c*c < n := by unfold n; omega
    omega
  have hk : (s+t)*(s+t)<5^n := by
    have hb : 25*(max s t * max s t)<4*5^n := hs.2.2
    have le := Nat.mul_self_le_mul_self (show s+t ≤ 2*max s t by omega)
    rw [show 2*max s t*(2*max s t) = 4*(max s t*max s t) by
      rw [show (4:Nat)=2*2 by decide]; ac_rfl] at le
    omega
  have ll := Nat.mul_self_le_mul_self hp
  rw [show c*(s+t)*(c*(s+t))=c*c*((s+t)*(s+t)) by ac_rfl] at ll
  have lt := Nat.mul_lt_mul_of_pos_right big (Nat.mul_pos hs.1 hs.1)
  have le := Nat.mul_le_mul_left (5^n) (Nat.le_of_lt hk)
  omega


-- A scaled rational identity. The weights are r/s and the target is p/q.
def SumEq (p q r s x a y b : Nat) :=
  p*(s*(a*b)) = q*(s*x*b + r*y*a)



inductive Digit where
  | two | three | four

def radix : Digit → Nat
  | .two => 2
  | .three => 6
  | .four => 12

def off : Digit → Nat
  | .two => 1
  | .three => 2
  | .four => 3

def scale : List Digit → Nat
  | [] => 1
  | d :: w => radix d * scale w

def offset : List Digit → Nat
  | [] => 0
  | d :: w => off d * scale w + offset w

theorem factors (w : List Digit) :
    ∃ a b, scale w=word a b ∧ max a b ≤ w.length ∧ w.length ≤ a+b := by
  induction w with
  | nil => exact ⟨0,0,by decide,by decide,by decide⟩
  | cons d w ih =>
    obtain ⟨a,b,e,f,g⟩ := ih
    rw [List.length_cons,scale,e]
    unfold word
    cases d with
    | two =>
      refine ⟨a+1,b,?_,by omega,by omega⟩
      rw [Nat.pow_succ]; change 2*(2^a*6^b) = _; ac_rfl
    | three =>
      refine ⟨a,b+1,?_,by omega,by omega⟩
      rw [Nat.pow_succ]; change 6*(2^a*6^b) = _; ac_rfl
    | four =>
      refine ⟨a+1,b+1,?_,by omega,by omega⟩
      rw [Nat.pow_succ,Nat.pow_succ]; change (2*6)*(2^a*6^b) = _; ac_rfl

theorem scale_pos (w : List Digit) : 0 < scale w := by
  obtain ⟨a,b,e,_,_⟩ := factors w
  rw [e]
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

structure Code where
  pre : List Digit
  cycle : List Digit
  valid : 0 < cycle.length

def num (x : Code) := offset x.pre * (scale x.cycle - 1) + offset x.cycle
def den (x : Code) := scale x.pre * (scale x.cycle - 1)

theorem cycle_pos (x : Code) : 1 < scale x.cycle := by
  have h := x.valid
  cases e : x.cycle with
  | nil => rw [e] at h; contradiction
  | cons d w =>
    rw [scale]
    have h' := scale_pos w
    cases d <;> simp only [radix] <;> omega

theorem den_pos (x : Code) : 0 < den x :=
  Nat.mul_pos (scale_pos _) (by have h := cycle_pos x; omega)



def Prime (P : Nat) : Prop := 1<P ∧ ∀ d, d ∣ P → d=1 ∨ d=P

theorem primeCop {P x : Nat} (hp : Prime P) (hx : ¬ P ∣ x) : Nat.Coprime P x := by
  rw [Nat.coprime_iff_gcd_eq_one]
  rcases hp.2 _ (Nat.gcd_dvd_left P x) with h|h
  · exact h
  · have hh := Nat.gcd_dvd_right P x
    rw [h] at hh
    exact False.elim (hx hh)

theorem primeTwo : Prime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  obtain ⟨k,hk⟩ := hd
  have le := Nat.le_of_dvd (by decide : 0<2) (show d∣2 from ⟨k,hk⟩)
  by_cases h : d=0
  · rw [h,Nat.zero_mul] at hk; contradiction
  omega

theorem stripP {P : Nat} (pr : Prime P) (n x : Nat) (h : ¬ P^(n+1) ∣ x) :
    ∃ u, Nat.Coprime P u ∧ x ∣ P^n*u := by
  induction n generalizing x with
  | zero =>
    exact ⟨x,primeCop pr (by simpa using h),by simp⟩
  | succ n ih =>
    by_cases hx : P ∣ x
    · obtain ⟨w,rfl⟩ := hx
      have hw : ¬ P^(n+1) ∣ w := by
        intro e
        obtain ⟨t,ht⟩ := e
        exact h ⟨t,by rw [ht,Nat.pow_succ P (n+1)]; ac_rfl⟩
      obtain ⟨u,hu,t,ht⟩ := ih w hw
      exact ⟨u,hu,t,by rw [Nat.pow_succ,Nat.mul_comm (P^n) P,Nat.mul_assoc P,ht]; ac_rfl⟩
    · exact ⟨x,primeCop pr hx,
        P^(n+1),Nat.mul_comm _ _⟩

theorem shareP {P : Nat} (pr : Prime P) {n p q r s x a y b : Nat}
    (eq : SumEq p q r s x a y b) (pa : 0<a) (pb : 0<b)
    (hp : Nat.Coprime P p) (hs : Nat.Coprime P s)
    (hq : P^(n+1) ∣ q) : P^(n+1) ∣ a ∨ P^(n+1) ∣ b := by
  by_cases h : P^(n+1) ∣ a
  · exact Or.inl h
  apply Or.inr
  apply Classical.byContradiction
  intro k
  obtain ⟨u,hu,i,hi⟩ := stripP pr n a h
  obtain ⟨v,hv,j,hj⟩ := stripP pr n b k
  let D := P^n*(u*v)
  have ha : D = a*(i*v) := by unfold D; rw [← Nat.mul_assoc,hi]; ac_rfl
  have hb : D = b*(j*u) := by unfold D; rw [Nat.mul_comm u v,← Nat.mul_assoc,hj]; ac_rfl
  have ee : p*s*D = q*(s*x*(i*v) + r*y*(j*u)) := by
    apply Nat.mul_left_cancel (Nat.mul_pos pa pb)
    calc
      _ = p*(s*(a*b))*D := by ac_rfl
      _ = q*(s*x*b + r*y*a)*D := by rw [eq]
      _ = q*(s*x*b*D + r*y*a*D) := by rw [Nat.mul_assoc q, Nat.add_mul]
      _ = q*(s*x*b*(a*(i*v)) + r*y*a*(b*(j*u))) := by rw [← ha, ← hb]
      _ = _ := by simp only [Nat.mul_add]; ac_rfl
  have dd : P^(n+1) ∣ p*s*D := by rw [ee]; exact Nat.dvd_trans hq (Nat.dvd_mul_right _ _)
  have f := ((hp.mul_right hs).pow_left (n+1)).dvd_of_dvd_mul_left dd
  unfold D at f
  rw [Nat.pow_succ] at f
  have f' := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (show 0<P by have := pr.1; omega)) f
  have hc := hu.mul_right hv
  have bad := hc.dvd_of_dvd_mul_left (show P ∣ u*v*1 by simpa using f')
  have le := Nat.le_of_dvd (by decide : 0<1) bad
  have := pr.1
  omega
theorem cycleOneP {P : Nat} (h2 : Nat.Coprime P 2) (h6 : Nat.Coprime P 6) (x : Code) (n : Nat) (hd : P^n ∣ den x) :
    ∃ a b, 0<a+b ∧ One (P^n) (word a b) ∧ max a b ≤ x.cycle.length := by
  obtain ⟨i,j,e,_,_⟩ := factors x.pre
  have cop : Nat.Coprime P (scale x.pre) := by
    rw [e]
    exact (h2.pow_right i).mul_right
      (h6.pow_right j)
  unfold den at hd
  have h := (cop.pow_left n).dvd_of_dvd_mul_left hd
  obtain ⟨a,b,eq,le,lt⟩ := factors x.cycle
  obtain ⟨t,ht⟩ := h
  have c := cycle_pos x
  exact ⟨a,b,Nat.lt_of_lt_of_le x.valid lt,⟨t, by omega⟩,le⟩


theorem primePowerObstruction {P n p q r s : Nat} (pr : Prime P) (large : 5≤P)
    (x y : Code) (hp : Nat.Coprime P p) (hs : Nat.Coprime P s)
    (hq : P^(n+1) ∣ q) (eq : SumEq p q r s (num x) (den x) (num y) (den y)) :
    ∃ a b, 0<a+b ∧ One (P^(n+1)) (word a b) ∧
      max a b ≤ max x.cycle.length y.cycle.length := by
  have h2 : Nat.Coprime P 2 := primeCop pr (by
    intro d
    have := Nat.le_of_dvd (by decide : 0<2) d
    omega)
  have h3 : Nat.Coprime P 3 := primeCop pr (by
    intro d
    have := Nat.le_of_dvd (by decide : 0<3) d
    omega)
  have h6 : Nat.Coprime P 6 := h2.mul_right h3
  rcases shareP pr eq (den_pos x) (den_pos y) hp hs hq with e|e
  · obtain ⟨a,b,g,h,k⟩ := cycleOneP h2 h6 x _ e
    exact ⟨a,b,g,h,by omega⟩
  · obtain ⟨a,b,g,h,k⟩ := cycleOneP h2 h6 y _ e
    exact ⟨a,b,g,h,by omega⟩

theorem dyadOne (x : Code) {n : Nat} (h : 2^n ∣ den x) :
    n ≤ 2*x.pre.length := by
  have odd : Nat.Coprime 2 (scale x.cycle-1) := by
    apply primeCop primeTwo
    have e := x.valid
    cases hw : x.cycle with
    | nil => rw [hw] at e; contradiction
    | cons d w =>
      have pos := scale_pos w
      cases d <;> simp only [scale,radix] <;> omega
  unfold den at h
  rw [Nat.mul_comm] at h
  have hp := (odd.pow_left n).dvd_of_dvd_mul_left h
  obtain ⟨a,b,e,f,_⟩ := factors x.pre
  rw [e] at hp
  unfold word at hp
  rw [show (6:Nat)=2*3 by decide,Nat.mul_pow,← Nat.mul_assoc,← Nat.pow_add,Nat.mul_comm] at hp
  have cp := ((show Nat.Coprime 2 3 by decide).pow_right b).pow_left n
  have le := Nat.le_of_dvd (Nat.pow_pos (by decide : 0<2)) (cp.dvd_of_dvd_mul_left hp)
  by_cases k : a+b<n
  · have := Nat.pow_lt_pow_right (by decide : 1<2) k
    omega
  omega

theorem dyadicBound {n p r s : Nat} (x y : Code)
    (hs : s=1 ∨ s=2) (hp : Nat.Coprime 2 p)
    (eq : SumEq p (2^n) r s (num x) (den x) (num y) (den y)) :
    n ≤ 2*max x.pre.length y.pre.length + 1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      have aux : 2^(n+1) ∣ den x ∨ 2^(n+1) ∣ den y := by
        rcases hs with h|h
        · subst s
          exact shareP primeTwo eq (den_pos x) (den_pos y) hp (by decide)
            (Nat.pow_dvd_pow 2 (by omega))
        · subst s
          have e : SumEq p (2^(n+1)) r 1 (2*num x) (den x) (num y) (den y) := by
            unfold SumEq at *
            rw [Nat.pow_succ 2 (n+1)] at eq
            simp only [Nat.one_mul]
            apply Nat.mul_left_cancel (by decide : 0<2)
            calc
              _ = p*(2*(den x*den y)) := by ac_rfl
              _ = _ := eq
              _ = _ := by ac_rfl
          exact shareP primeTwo e (den_pos x) (den_pos y) hp (by decide) (Nat.dvd_refl _)
      rcases aux with h|h
      · have := dyadOne x h; omega
      · have := dyadOne y h; omega


noncomputable def total (x y : Code) :=
  x.pre.length+x.cycle.length+y.pre.length+y.cycle.length

theorem periodBound (N : Nat) :
    ∃ n : Nat, N<n ∧ ∀ (p q r s : Nat) (x y : Code),
      Nat.Coprime 5 p → Nat.Coprime 5 s → 5^n ∣ q →
      SumEq p q r s (num x) (den x) (num y) (den y) →
      4*5^n ≤ 25*(max x.cycle.length y.cycle.length * max x.cycle.length y.cycle.length) := by
  obtain ⟨n,hn,h⟩ := largeVectors N
  refine ⟨n,hn,?_⟩
  intro p q r s x y hp hs hq eq
  cases n with
  | zero => omega
  | succ n =>
    have prime5 : Prime 5 := by
      refine ⟨by decide,?_⟩
      intro d hd
      have le := Nat.le_of_dvd (by decide : 0<5) hd
      obtain ⟨k,hk⟩ := hd
      have cases5 : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
      rcases cases5 with e|e|e|e|e|e <;> subst d <;> omega
    obtain ⟨a,b,e,f,g⟩ := primePowerObstruction prime5 (by decide) x y hp hs hq eq
    exact Nat.le_trans (h a b e f) (Nat.mul_le_mul_left 25
      (Nat.mul_self_le_mul_self g))

theorem lengthBound (N : Nat) :
    ∃ n : Nat, N<n ∧ ∀ (p r s : Nat) (x y : Code),
      Nat.Coprime 5 p → Nat.Coprime 5 s →
      SumEq p (5^n) r s (num x) (den x) (num y) (den y) →
      4*5^n ≤ 25*(total x y * total x y) := by
  obtain ⟨n,hn,h⟩ := periodBound N
  refine ⟨n,hn,?_⟩
  intro p r s x y hp hs eq
  exact Nat.le_trans (h p _ r s x y hp hs (Nat.dvd_refl _) eq)
    (Nat.mul_le_mul_left 25 (Nat.mul_self_le_mul_self (by unfold total; omega)))


-- Finite exceptional-prime estimate; K is a common digit budget.
def prodN (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => prodN f n * f n

theorem prodBound {f : Nat → Nat} (n e : Nat)
    (h : ∀ i, i<n → 0<f i ∧ f i ≤ 2^e) :
    0<prodN f n ∧ prodN f n ≤ 2^(e*n) := by
  induction n with
  | zero => simp [prodN]
  | succ n ih =>
    obtain ⟨p,l⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨q,m⟩ := h n (by omega)
    rw [prodN,Nat.mul_succ,Nat.pow_add]
    exact ⟨Nat.mul_pos p q,Nat.mul_le_mul l m⟩

theorem prodDvd {f : Nat → Nat} {n i p : Nat} (hi : i<n) (d : p ∣ f i) :
    p ∣ prodN f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prodN]
    by_cases e : i=n
    · subst i
      rw [Nat.mul_comm]
      exact Nat.dvd_trans d (Nat.dvd_mul_right _ _)
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

def term (i j : Nat) := max 1 (word i j - 1)
def boxProd (K : Nat) := prodN (fun i => prodN (term i) (K+1)) (K+1)

theorem boxBound (K : Nat) :
    0 < boxProd K ∧ boxProd K ≤ 2^(4*K*(K+1)*(K+1)) := by
  apply prodBound
  intro i hi
  apply prodBound
  intro j hj
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show i≤K by omega)
  have b := Nat.pow_le_pow_right (by decide : 0<6) (show j≤K by omega)
  have h : word i j ≤ 2^(4*K) := by
    calc
      _ ≤ 2^K * 6^K := Nat.mul_le_mul a b
      _ = (2*6)^K := (Nat.mul_pow 2 6 K).symm
      _ ≤ (2^4)^K := Nat.pow_le_pow_left (by decide) K
      _ = _ := (Nat.pow_mul 2 4 K).symm
  have hp : 0 < 2^(4*K) := Nat.pow_pos (by decide)
  unfold term
  omega

theorem countDivisors (ps : List Nat) (nd : ps.Nodup) (M : Nat) (pos : 0<M)
    (h : ∀ p, p ∈ ps → Prime p ∧ p ∣ M) : 2^ps.length ≤ M := by
  induction ps generalizing M with
  | nil => simpa using pos
  | cons p ps ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨pr,c,hc⟩ := h p (by simp)
    subst M
    have pc : 0<c := by
      by_cases e : c=0
      · rw [e,Nat.mul_zero] at pos; omega
      omega
    have aux : ∀ r, r ∈ ps → Prime r ∧ r ∣ c := by
      intro r hr
      obtain ⟨rr,d⟩ := h r (by simp [hr])
      have ne : ¬ r ∣ p := by
        intro t
        rcases pr.2 r t with e|e
        · have := rr.1; omega
        · subst r; exact out hr
      exact ⟨rr,(primeCop rr ne).dvd_of_dvd_mul_left d⟩
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm p c]
    exact Nat.mul_le_mul (ih tail c pc aux) pr.1

def Short (K P : Nat) := Prime P ∧ 5≤P ∧
  ∃ (p r s : Nat) (x y : Code), Nat.Coprime P p ∧ Nat.Coprime P s ∧
    SumEq p P r s (num x) (den x) (num y) (den y) ∧
    max x.cycle.length y.cycle.length ≤ K

theorem exceptionalPrimes (K : Nat) (ps : List Nat) (nd : ps.Nodup)
    (h : ∀ P, P ∈ ps → Short K P) :
    ps.length ≤ 4*K*(K+1)*(K+1) := by
  obtain ⟨pos,le⟩ := boxBound K
  have d : ∀ P, P ∈ ps → Prime P ∧ P ∣ boxProd K := by
    intro P hP
    obtain ⟨pr,l,p,r,s,x,y,hp,hs,eq,m⟩ := h P hP
    obtain ⟨a,b,ab,one,small⟩ := primePowerObstruction (n:=0) pr l x y hp hs
      (by simp) eq
    have w : 1<word a b := by
      have ea : a+1≤2^a := Nat.lt_pow_self (by decide)
      have eb : b+1≤6^b := Nat.lt_pow_self (by decide)
      have hc := Nat.mul_le_mul ea eb
      rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hc
      unfold word
      omega
    refine ⟨pr,?_⟩
    unfold boxProd
    apply prodDvd (i:=a) (by omega)
    apply prodDvd (i:=b) (by omega)
    unfold term
    rw [Nat.max_eq_right (by omega : 1 ≤ word a b - 1)]
    simpa using sub one
  have bound := Nat.le_trans (countDivisors ps nd _ pos d) le
  by_cases e : 4*K*(K+1)*(K+1)<ps.length
  · have := Nat.pow_lt_pow_right (by decide : 1<2) e
    omega
  omega

end Period

