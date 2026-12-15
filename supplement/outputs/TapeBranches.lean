import TapeEquivalence

/-! A conventional path definition with a binary choice stream, a time
bound on every enabled path, and existential acceptance. The polynomial
is measured on the actual tape spelling, with arbitrary coefficient. -/
namespace Cofinal.Tape
open W
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev Choices := Nat → Bool
def consChoice (b : Bool) (s : Choices) : Choices
  | 0 => b
  | i+1 => s i
def rest (s : Choices) : Choices := fun i => s (i+1)

variable {n : Nat}
def follow (M : Machine n) (A : Lang) (d : Bool) : Nat → State n → Choices → Option Bool
  | 0,_,_ => none
  | t+1,s,c =>
    match tick A s (instr M s.pc) with
    | .stop b => some b
    | .step s' => follow M A d t s' c
    | .fork s1 s2 => follow M A d t (if d && c 0 then s2 else s1) (rest c)

def Outcomes (f : Choices → Option Bool) (b : Bool) :=
  (∀ c, f c ≠ none) ∧ (b = true ↔ ∃ c, f c = some true)
def Summary (f : Choices → Option Bool) : Option Bool → Prop
  | none => ∃ c, f c = none
  | some b => Outcomes f b
def branching (d : Bool) (f g : Choices → Option Bool) := fun c =>
  if d && c 0 then g (rest c) else f (rest c)
def mergeEval (d : Bool) (u v : Option Bool) :=
  if d then u.bind (fun b => v.map fun a => b || a) else u

theorem fork_summary {f g : Choices → Option Bool} {u v : Option Bool}
    (p : Summary f u) (q : Summary g v) (d : Bool) :
    Summary (branching d f g) (mergeEval d u v) := by
  cases u with
  | none =>
    obtain ⟨c,h⟩ := p
    cases d <;> exact ⟨consChoice false c,h⟩
  | some b =>
    obtain ⟨p1,p2⟩ := p
    cases d with
    | false =>
      exact ⟨fun c => p1 (rest c),p2.trans
        ⟨fun ⟨c,h⟩ => ⟨consChoice false c,h⟩,fun ⟨c,h⟩ => ⟨rest c,h⟩⟩⟩
    | true =>
      cases v with
      | none =>
        obtain ⟨c,h⟩ := q
        exact ⟨consChoice true c,h⟩
      | some a =>
        obtain ⟨q1,q2⟩ := q
        change Outcomes (branching true f g) (b || a)
        constructor
        · intro c
          unfold branching; split
          · exact q1 _
          · exact p1 _
        · rw [Bool.or_eq_true,p2,q2]
          constructor
          · rintro (⟨c,h⟩|⟨c,h⟩)
            · exact ⟨consChoice false c,h⟩
            · exact ⟨consChoice true c,h⟩
          · rintro ⟨c,h⟩
            unfold branching at h; split at h
            · exact Or.inr ⟨_,h⟩
            · exact Or.inl ⟨_,h⟩

theorem follow_summary (M : Machine n) (A : Lang) (d : Bool) (t : Nat) (s : State n) :
    Summary (follow M A d t s) (eval M A d t s) := by
  induction t generalizing s with
  | zero => exact ⟨fun _ => false,rfl⟩
  | succ t ih =>
    rw [eval]
    cases e : tick A s (instr M s.pc) with
    | stop b =>
      have h : follow M A d (t+1) s = fun _ => some b := by
        funext c; rw [follow,e]
      rw [h]
      exact ⟨fun _ => by simp,⟨fun hb => ⟨fun _ => false,congrArg some hb⟩,
        fun ⟨_,hb⟩ => Option.some.inj hb⟩⟩
    | step a =>
      have h : follow M A d (t+1) s = follow M A d t a := by
        funext c; rw [follow,e]
      rw [h]; exact ih a
    | fork a b =>
      have h : follow M A d (t+1) s =
          branching d (follow M A d t a) (follow M A d t b) := by
        funext c; rw [follow,e]; unfold branching
        cases (d && c 0) <;> rfl
      rw [h]; exact fork_summary (ih a) (ih b) d

theorem eval_iff_paths (M : Machine n) (A : Lang) (d : Bool) (t : Nat) (s : State n) (b : Bool) :
    eval M A d t s = some b ↔
    (∀ c, follow M A d t s c ≠ none) ∧
      (b = true ↔ ∃ c, follow M A d t s c = some true) := by
  have h := follow_summary M A d t s
  cases e : eval M A d t s with
  | none =>
    rw [e] at h
    obtain ⟨c,hc⟩ := h
    exact ⟨by simp,fun p => False.elim (p.1 c hc)⟩
  | some v =>
    rw [e] at h
    change Outcomes _ v at h
    constructor
    · intro t; exact Option.some.inj t ▸ h
    · intro a
      exact congrArg some (Bool.eq_iff_iff.mpr (h.2.trans a.2.symm))

theorem follow_later (M : Machine n) (A : Lang) (d : Bool) {t u : Nat}
    (s : State n) (c : Choices) {b : Bool}
    (e : follow M A d t s c = some b) (l : t ≤ u) :
    follow M A d u s c = some b := by
  induction t generalizing s c u with
  | zero => contradiction
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      rw [follow] at e ⊢
      cases r : tick A s (instr M s.pc) <;> rw [r] at e
      · exact e
      · exact ih _ _ e (by omega)
      · exact ih _ _ e (by omega)
theorem eval_later (M : Machine n) (A : Lang) (d : Bool) {t u : Nat}
    (s : State n) {b : Bool} (e : eval M A d t s = some b) (l : t ≤ u) :
    eval M A d u s = some b := by
  rw [eval_iff_paths] at e ⊢
  have eq : follow M A d u s = follow M A d t s := by
    funext c
    cases h : follow M A d t s c with
    | none => exact False.elim (e.1 c h)
    | some v => exact follow_later M A d s c h l
  rw [eq];exact e


def tapeBound (c k : Nat) (x : W) := c * ((spell x).length+1)^k
def DecidesOn (M : Machine n) (A : Lang) (d : Bool) (c k : Nat) (L : Lang) :=
  ∀ x, (∀ choices, follow M A d (tapeBound c k x) (start n x) choices ≠ none) ∧
    (L x = true ↔ ∃ choices t, follow M A d t (start n x) choices = some true)

def Conventional (A : Lang) (d : Bool) : Class := fun L =>
  ∃ n, ∃ (M : Machine n) (c k : Nat), DecidesOn M A d c k L

theorem decidesOn_iff (M : Machine n) (A : Lang) (d : Bool) (c k : Nat) (L : Lang) :
    DecidesOn M A d c k L ↔
    ∀ x, eval M A d (tapeBound c k x) (start n x) = some (L x) := by
  have h (x : W) (all : ∀ z, follow M A d (tapeBound c k x) (start n x) z ≠ none) :
      (∃ z t, follow M A d t (start n x) z = some true) ↔
      (∃ z, follow M A d (tapeBound c k x) (start n x) z = some true) := by
    constructor
    · rintro ⟨z,t,e⟩
      refine ⟨z,?_⟩
      rcases Nat.le_total t (tapeBound c k x) with s|s
      · exact follow_later M A d _ _ e s
      · cases q : follow M A d (tapeBound c k x) (start n x) z with
        | none => exact False.elim (all z q)
        | some b => exact (follow_later M A d _ _ q s).symm.trans e
    · rintro ⟨z,e⟩; exact ⟨z,_,e⟩
  simp only [DecidesOn,eval_iff_paths]
  exact forall_congr' (fun x => and_congr_right fun a => iff_congr Iff.rfl (h x a))

theorem tapeBound_le (c k : Nat) (x : W) : tapeBound c k x ≤ sz x^(c+k) := by
  rw [tapeBound,spell_length,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (TM.const_pow (two x) c)
theorem conventional_eq (A : Lang) (d : Bool) : Standard A d = Conventional A d := by
  funext L; apply propext; constructor
  · rintro ⟨n,M,k,h⟩
    refine ⟨n,M,1,k,(decidesOn_iff ..).mpr ?_⟩
    simpa only [tapeBound,spell_length,Nat.one_mul] using h
  · rintro ⟨n,M,c,k,h⟩
    exact ⟨n,M,c+k,fun x => eval_later M A d _ ((decidesOn_iff ..).mp h x) (tapeBound_le c k x)⟩

theorem path_classes :
    ∀ A, P A = Conventional A false ∧ NP A = Conventional A true :=
  fun A => ⟨(time_eq_standard A false).trans (conventional_eq A false),
    (time_eq_standard A true).trans (conventional_eq A true)⟩

theorem path_uniform (F : Lang → Bool → Lang) :
    (∃ e k, ∀ A d x, run (sz x^k) d e A x = F A d x) ↔
    (∃ n, ∃ (M : Machine n) (c k : Nat), ∀ A d, DecidesOn M A d c k (F A d)) := by
  rw [full_uniform]
  constructor
  · rintro ⟨n,M,k,h⟩
    refine ⟨n,M,1,k,fun A d => (decidesOn_iff ..).mpr ?_⟩
    simpa only [tapeBound,spell_length,Nat.one_mul] using h A d
  · rintro ⟨n,M,c,k,h⟩
    exact ⟨n,M,c+k,fun A d x => eval_later M A d _
      ((decidesOn_iff ..).mp (h A d) x) (tapeBound_le c k x)⟩

theorem oracle_multitape_equivalence :
    (∀ A, P A = Conventional A false ∧ NP A = Conventional A true) ∧
    (∀ F : Lang → Bool → Lang, (∃ e k, ∀ A d x, run (sz x^k) d e A x = F A d x) ↔
      ∃ n, ∃ (M : Machine n) (c k : Nat), ∀ A d, DecidesOn M A d c k (F A d)) ∧
    (∃ (M : Machine 8) (j : Nat), ∀ A d e x g,
      eval M A d (sz (pkt e x g)^j) (start 8 (pkt e x g)) = some (run g d e A x)) ∧
    (∀ A s, answer A s = true ↔ ∃ x, s = writeQuery x ∧ A x = true) :=
  ⟨path_classes,path_uniform,universal_run,oracle_semantics⟩

#print axioms eval_iff_paths
#print axioms path_classes
#print axioms path_uniform
#print axioms oracle_multitape_equivalence
end Cofinal.Tape
