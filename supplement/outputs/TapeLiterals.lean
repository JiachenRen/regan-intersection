import TapeHost

/-! Literal exceptions in dynamically loaded programs. The two traversals
are synchronized, so no numerical encoding of a tree is needed. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2000000

def scan (z : W) :=
  let x := l (l z)
  let y := l (r z)
  let a := r (l z)
  let b := r (r z)
  if paired nilO (l z) then
    if paired nilO x then
      if paired nilO y then p (p (l x) (p (r x) a)) (p (l y) (p (r y) b)) else u 0
    else
      if paired nilO y then u 0 else if decide (num x=num y) then p a b else u 0
  else u 1

theorem scan_ok : Realizes (fun _ z => scan z) := by
  have x := left.comp left
  have y := left.comp right
  have a := right.comp left
  have b := right.comp right
  have s := (left.comp x).pair ((right.comp x).pair a)
  have t := (left.comp y).pair ((right.comp y).pair b)
  have reject := constant (u 0)
  exact Realizes.cond (paired_ok.on left)
    (Realizes.cond (paired_ok.on x) (Realizes.cond (paired_ok.on y) (s.pair t) reject)
      (Realizes.cond (paired_ok.on y) reject (Realizes.cond (x.equalNum y) (a.pair b) reject)))
    (constant (u 1))

theorem scan_trace (x y : W) {a b v : W} {A : Lang} {B n : Nat}
    (s : sz (p (p x a) (p y b)) ≤ B)
    (h : Walk paired (fun _ z => scan z) A B n (p a b) v) :
    ∃ j, j+1 ≤ sz x+n ∧ Walk paired (fun _ z => scan z) A B j (p (p x a) (p y b))
      (if x=y then v else u 0) := by
  have dead : Walk paired (fun _ z => scan z) A B 0 (u 0) (u 0) :=
    .done ((two _).trans s) rfl

  induction x generalizing a b v y n with
  | u i =>
    cases y with
    | u j =>
      by_cases e : i=j
      · subst j; rw [if_pos rfl]
        refine ⟨n+1,by rw [sz];omega,.more s (decide_eq_true rfl) ?_⟩
        simpa [scan,paired,l,r,num] using h
      · rw [if_neg (by simp [e])]
        refine ⟨1,by rw [sz];omega,.more s (decide_eq_true rfl) ?_⟩
        simpa [scan,paired,l,r,num,e] using dead
    | p q t =>
      rw [if_neg (by simp)]
      refine ⟨1,by rw [sz];omega,.more s (decide_eq_true rfl) ?_⟩
      simpa [scan,paired,l,r,num] using dead
  | p u' v' fu fv =>
    cases y with
    | u i =>
      rw [if_neg (by simp)]
      refine ⟨1,by have := two (p u' v');omega,.more s (decide_eq_true rfl) ?_⟩
      simpa [scan,paired,l,r,num] using dead
    | p q t =>
      obtain ⟨k,hk,rk⟩ := fv t (by simp only [sz] at *; omega) h
      obtain ⟨j,hj,rj⟩ := fu q (by simp only [sz] at *; omega) rk
      refine ⟨j+1,by rw [sz];omega,.more s (decide_eq_true rfl) ?_⟩
      simp only [W.p.injEq,← ite_and] at rj ⊢
      simpa [scan,paired,l,r,num] using rj

theorem decide_u {P : Condition} (h : Realizes (fun A w => u (P A w).toNat)) : Decides P := by
  convert h.numIs 1 using 1
  funext A w; cases P A w <;> rfl

theorem equal_ok : Decides (fun _ w => decide (l w=r w)) := by
  have i := (left.pair (constant (u 0))).pair (right.pair (constant (u 0)))
  apply decide_u
  apply iterateFrom i paired_ok scan_ok 10
  intro A w
  have big : 2*sz w+6 ≤ sz w^10 := linear_pow (two w) 2 6 (Nat.le_refl _)
  have h := small w
  have z : Walk paired (fun _ z => scan z) A (sz w^10) 1 (p (u 0) (u 0)) (u 1) :=
    .more (by simp only [sz]; omega) (decide_eq_true rfl) (.done (by change 3 ≤ _; omega) rfl)
  obtain ⟨j,hj,rj⟩ := scan_trace (l w) (r w) (by simp only [sz];omega) z
  refine ⟨j,by omega,?_⟩
  by_cases e : l w = r w
  · rw [if_pos e] at rj; simp only [decide_eq_true e]; exact rj
  · rw [if_neg e] at rj; simp only [decide_eq_false e]; exact rj

def locate (w : W) :=
  if paired nilO (r w) then
    if decide (l w=l (r w)) then u 1 else p (l w) (r (r w))
  else u 0

theorem locate_trace (x t : W) {A : Lang} {B : Nat} (s : sz x+sz t ≤ B) :
    ∃ n ≤ sz t, Walk paired (fun _ w => locate w) A B n (p x t) (u (lookup x t).toNat) := by
  have := two x
  induction t with
  | u i =>
    refine ⟨1,by rw [sz];omega,.more s (decide_eq_true rfl) ?_⟩
    exact .done (by change 2 ≤ _;omega) rfl
  | p y t _ ih =>
    rw [sz] at s ⊢; have := two y
    by_cases h : x=y
    · refine ⟨1,by omega,.more s (decide_eq_true rfl) ?_⟩
      simp [locate,lookup,h,l,r,paired]
      exact .done (by change 3 ≤ _;omega) rfl
    obtain ⟨n,b,a⟩ := ih (by omega)
    exact ⟨n+1,by omega,.more s (decide_eq_true rfl) (by simpa [locate,lookup,l,r,paired,h] using a)⟩
theorem literal_ok : Decides (fun _ w => lookup (l w) (r w)) := by
  have test := equal_ok.on (left.pair (left.comp right))
  have t : Realizes (fun _ w => locate w) := Realizes.cond (paired_ok.on right)
    (Realizes.cond test (constant (u 1)) (left.pair (right.comp right))) (constant (u 0))
  apply decide_u
  apply iterateFrom (left.pair right) paired_ok t 2
  intro A x
  have h := small x
  have b : 2*sz x ≤ sz x^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (two x)
  obtain ⟨n,hn,r⟩ := locate_trace (l x) (r x) (A:=A) (B:=sz x^2) (by omega)
  exact ⟨n,by omega,r⟩

#print axioms literal_ok
end Cofinal.Tape.TM.StackVM
