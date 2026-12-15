import TapeCompiler
import TapeRaw

/-! Polynomial equivalence for the finite instruction table. A single
translated program and exponent work simultaneously for all oracles,
inputs and both modes. -/
namespace Cofinal.Tape
open W
set_option autoImplicit false

def table (g : Nat) (d : Bool) (e : W) (A : Lang) (x : W) :=
  raw d e (cut g A) g 0 x (u 0)

def TableTime (A : Lang) (d : Bool) : Class := fun L =>
  ∃ (e : W) (k : Nat), ∀ x, table (sz x^k) d e A x = L x
def StandardP (A : Lang) := Standard A false
def StandardNP (A : Lang) := Standard A true

theorem vm_on_image {n : Nat} (M : Machine n) (x : W) (A : Lang) (d : Bool) (g : Nat) :
    run g d (image M) A x = table g d (image M) A x := enterImage M x A d g
theorem vm_on_table (a b e : W) (x : W) (A : Lang) (d : Bool) (g : Nat) :
    run g d (p (p a b) e) A x = table g d (p (p a b) e) A x := rfl

theorem from_tape {n : Nat} (M : Machine n) (k : Nat) :
    ∀ A d x v, eval M A d (sz x^k) (start n x) = some v →
      table (sz x^expand n k) d (image M) A x = v := by
  intro A d x v h
  rw [← vm_on_image]; exact compile_uniform M k A d x v h
theorem to_tape (e : W) (k : Nat) :
    ∀ A d x, eval (TM.machine e k) A d (sz x^TM.degree e k) (start 8 x) =
      some (table (sz x^k) d e A x) := TM.table_poly e k

theorem equivalence (A : Lang) (d : Bool) : TableTime A d = Standard A d := by
  funext L; apply propext; constructor
  · rintro ⟨e,k,h⟩
    exact ⟨8,TM.machine e k,TM.degree e k,fun x => (to_tape e k A d x).trans (congrArg some (h x))⟩
  · rintro ⟨n,M,k,h⟩
    exact ⟨image M,expand n k,fun x => from_tape M k A d x _ (h x)⟩
theorem oracle_classes :
    ∀ A, TableTime A false = StandardP A ∧ TableTime A true = StandardNP A :=
  fun A => ⟨equivalence A false,equivalence A true⟩

def TapeUniform (F : Lang → Bool → Lang) :=
  ∃ (n : Nat) (M : Machine n) (k : Nat), ∀ A d x,
    eval M A d (sz x ^ k) (start n x) = some (F A d x)
def TableUniform (F : Lang → Bool → Lang) :=
  ∃ (e : W) (k : Nat), ∀ A d x, table (sz x^k) d e A x = F A d x
theorem uniform_equivalence (F : Lang → Bool → Lang) : TableUniform F ↔ TapeUniform F := by
  constructor
  · rintro ⟨e,k,h⟩
    exact ⟨8,TM.machine e k,TM.degree e k,
      fun A d x => (to_tape e k A d x).trans (congrArg some (h A d x))⟩
  · rintro ⟨n,M,k,h⟩
    exact ⟨image M,expand n k,fun A d x => from_tape M k A d x _ (h A d x)⟩

theorem vm_table_uniform (a b e : W) (k : Nat) :
    ∀ A d x, eval (TM.machine (p (p a b) e) k) A d
      (sz x ^ TM.degree (p (p a b) e) k) (start 8 x) =
      some (run (sz x^k) d (p (p a b) e) A x) := to_tape _ _
-- A well-formed query has exactly one spelling. In particular a malformed
-- query cannot select a noncanonical spelling of a real oracle bit.
def stackSpelling : List W → List Letter
  | [] => []
  | x::xs => stackSpelling xs ++ writeQuery x

theorem single_code {s : List Letter} {x : W} :
    parse s = some [x] ↔ s = writeQuery x := by
  constructor
  · have inc_append (n : Nat) :
        List.replicate (n+1) Letter.inc = List.replicate n Letter.inc ++ [Letter.inc] := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ _ (n+1)]
        conv => lhs; rw [ih]
        rw [List.replicate_succ]; rfl
    have step (a : Letter) (xs ys : List W) (e : reduce a xs = some ys) :
        stackSpelling xs ++ [a] = stackSpelling ys := by
      match a,xs with
      | .zero,xs =>
        simp only [reduce,Option.some.injEq] at e; subst ys; rfl
      | .inc,u n::xs =>
        simp only [reduce,Option.some.injEq] at e; subst ys
        simp [stackSpelling,writeQuery,inc_append]
      | .node,x::y::xs =>
        simp only [reduce,Option.some.injEq] at e; subst ys
        simp [stackSpelling,writeQuery]
      | .inc,[] | .inc,p _ _::_ | .node,[] | .node,[_] => cases e
    have h (w : Option (List W)) (ys : List W)
        (ok : s.foldl (fun b a => Option.bind b (reduce a)) w = some ys) :
        ∃ xs, w = some xs ∧ stackSpelling xs ++ s = stackSpelling ys := by
      induction s generalizing w with
      | nil =>
        simp only [List.foldl_nil] at ok
        exact ⟨ys,ok,List.append_nil _⟩
      | cons a s ih =>
        obtain ⟨us,e,r⟩ := ih _ ok
        cases w with
        | none => cases e
        | some xs =>
          refine ⟨xs,rfl,?_⟩
          rw [← r,← step a xs us e,List.append_assoc,List.singleton_append]
    intro e
    obtain ⟨xs,i,j⟩ := h (some []) [x] e
    cases i
    simpa [stackSpelling] using j
  · rintro rfl
    unfold parse
    exact writeQuery_ok _ _
theorem spelling_injective : Function.Injective spell := by
  intro x y e
  have q : writeQuery x = writeQuery y := by rw [← writeQuery_rev,← writeQuery_rev,e]
  have h := single_code.mpr q
  rw [single_code.mpr (rfl : writeQuery x = writeQuery x)] at h
  simpa using h
theorem oracle_semantics (A : Lang) (s : List Letter) :
    answer A s = true ↔ ∃ x, s = writeQuery x ∧ A x = true := by
  constructor
  · unfold answer; intro h
    split at h
    · rename_i x e; exact ⟨x,single_code.mp e,h⟩
    · contradiction
  · rintro ⟨x,rfl,h⟩; rw [canonical_answer,h]
#print axioms oracle_semantics
#print axioms oracle_classes
#print axioms uniform_equivalence
#print axioms vm_table_uniform
end Cofinal.Tape
