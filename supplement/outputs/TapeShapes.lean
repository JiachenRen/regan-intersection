import TapeBuilders

/-! A total syntax test. Only exact shapes are reserved. Other words
with the same numerical tag must be interpreted as ordinary tables. -/
namespace Cofinal.Tape.TM.StackVM
open W
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
inductive Shape where
  | all
  | atom
  | exactly (n : Nat)
  | cell (a b : Shape)
def matchesShape : Shape → W → Bool
  | .all,_ => true
  | .atom,x => !(paired nilO x)
  | .exactly n,x => decide (x=u n)
  | .cell a b,x => paired nilO x && (matchesShape a (l x) && matchesShape b (r x))

theorem shape_ok (s : Shape) : Decides (fun _ x => matchesShape s x) := by
  induction s with
  | all => exact constDec true
  | atom => exact paired_ok.neg
  | exactly n => exact fixedEq (u n)
  | cell a b ha hb => exact paired_ok.conj ((ha.on left).conj (hb.on right))

theorem shape_cell {a b : Shape} {x : W} : matchesShape (.cell a b) x = true ↔
    ∃ v w, x=p v w ∧ matchesShape a v = true ∧ matchesShape b w = true := by
  cases x <;> simp [matchesShape,paired,l,r,and_assoc]
theorem shape_lit {i : Nat} {x : W} : matchesShape (.exactly i) x = true ↔ x=u i :=
  by rw [matchesShape,decide_eq_true_eq]
theorem shape_atom {x : W} : matchesShape .atom x = true ↔ ∃ n, x=u n := by
  cases x <;> simp [matchesShape,paired,l,r]

def shape1 := Shape.cell (.exactly 1) .all
def shape2 := Shape.cell (.exactly 2) (.cell .all .atom)
def shape3 := Shape.cell (.exactly 3) (.cell (.cell .all .atom) (.cell .all (.cell .all .atom)))
def shape4 := Shape.cell (.exactly 4) .all
def shape5 := Shape.cell (.exactly 5) (.cell (.cell .all .atom) (.cell .all .atom))
def shape6 := Shape.cell (.exactly 6) .atom
def shape7 := Shape.cell (.exactly 7) (.cell .all .atom)
def shape8 := Shape.cell (.exactly 8) (.cell (.cell .all .atom) .all)
def shape9 := Shape.cell (.exactly 9) (.cell (.cell .all (.cell .all .atom)) (.cell .atom .all))
def shape10 := Shape.cell (.exactly 10) (.cell .all .atom)
def classify (c : W) : Nat :=
  if matchesShape shape1 c then 1 else
  if matchesShape shape2 c then 2 else
  if matchesShape shape3 c then 3 else
  if matchesShape shape4 c then 4 else
  if matchesShape shape5 c then 5 else
  if matchesShape shape6 c then 6 else
  if matchesShape shape7 c then 7 else
  if matchesShape shape8 c then 8 else
  if matchesShape shape9 c then 9 else
  if matchesShape shape10 c then 10 else
  0
theorem classify_ok : Realizes (fun _ x => u (classify x)) := by
  have f :=
    Realizes.cond ((shape_ok shape1).on ident) (constant (u 1)) <|
    Realizes.cond ((shape_ok shape2).on ident) (constant (u 2)) <|
    Realizes.cond ((shape_ok shape3).on ident) (constant (u 3)) <|
    Realizes.cond ((shape_ok shape4).on ident) (constant (u 4)) <|
    Realizes.cond ((shape_ok shape5).on ident) (constant (u 5)) <|
    Realizes.cond ((shape_ok shape6).on ident) (constant (u 6)) <|
    Realizes.cond ((shape_ok shape7).on ident) (constant (u 7)) <|
    Realizes.cond ((shape_ok shape8).on ident) (constant (u 8)) <|
    Realizes.cond ((shape_ok shape9).on ident) (constant (u 9)) <|
    Realizes.cond ((shape_ok shape10).on ident) (constant (u 10)) <|
    constant (u 0)
  refine same_fn f ?_
  intro _ x
  unfold classify
  simp only [apply_ite u]

theorem byShape (P : W → Nat → Prop) (c : W)
  (t1 : ∀ a, P (p (u 1) a) 1)
  (t2 : ∀ e i, P (p (u 2) (p e (u i))) 2)
  (t3 : ∀ e i z s j, P (p (u 3) (p (p e (u i)) (p z (p s (u j))))) 3)
  (t4 : ∀ a, P (p (u 4) a) 4)
  (t5 : ∀ e i z j, P (p (u 5) (p (p e (u i)) (p z (u j)))) 5)
  (t6 : ∀ a, P (p (u 6) (u a)) 6)
  (t7 : ∀ S k, P (p (u 7) (p S (u k))) 7)
  (t8 : ∀ S k d, P (p (u 8) (p (p S (u k)) d)) 8)
  (t9 : ∀ e s j b t, P (p (u 9) (p (p e (p s (u j))) (p (u b) t))) 9)
  (t10 : ∀ z j, P (p (u 10) (p z (u j))) 10)
  (t0 : ∀ e, fallback e = true → P e 0) :
    P c (classify c) := by
  unfold classify
  split
  · rename_i h
    simp only [shape1,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,_⟩
    apply t1
  rename_i n1
  split
  · rename_i h
    simp only [shape2,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,⟨_,_,rfl,_,⟨i,rfl⟩⟩⟩
    apply t2
  rename_i n2
  split
  · rename_i h
    simp only [shape3,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,⟨_,_,rfl,⟨_,_,rfl,_,⟨i,rfl⟩⟩,⟨_,_,rfl,_,⟨_,_,rfl,_,⟨j,rfl⟩⟩⟩⟩⟩
    apply t3
  rename_i n3
  split
  · rename_i h
    simp only [shape4,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,_⟩
    apply t4
  rename_i n4
  split
  · rename_i h
    simp only [shape5,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,⟨_,_,rfl,⟨_,_,rfl,_,⟨i,rfl⟩⟩,⟨_,_,rfl,_,⟨j,rfl⟩⟩⟩⟩
    apply t5
  rename_i n5
  split
  · rename_i h
    simp only [shape6,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,⟨a,rfl⟩⟩
    apply t6
  rename_i n6
  split
  · rename_i h
    simp only [shape7,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,⟨_,_,rfl,_,⟨k,rfl⟩⟩⟩
    apply t7
  rename_i n7
  split
  · rename_i h
    simp only [shape8,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,⟨_,_,rfl,⟨_,_,rfl,_,⟨k,rfl⟩⟩,_⟩⟩
    apply t8
  rename_i n8
  split
  · rename_i h
    simp only [shape9,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,⟨_,_,rfl,⟨_,_,rfl,_,⟨_,_,rfl,_,⟨j,rfl⟩⟩⟩,⟨_,_,rfl,⟨b,rfl⟩,_⟩⟩⟩
    apply t9
  rename_i n9
  split
  · rename_i h
    simp only [shape10,shape_cell,shape_lit,shape_atom] at h
    rcases h with ⟨_,_,rfl,rfl,⟨_,_,rfl,_,⟨j,rfl⟩⟩⟩
    apply t10
  rename_i n10
  apply t0
  unfold fallback; split
  · apply False.elim; apply n1; simp [shape1,matchesShape,paired,l,r]
  · apply False.elim; apply n2; simp [shape2,matchesShape,paired,l,r]
  · apply False.elim; apply n3; simp [shape3,matchesShape,paired,l,r]
  · apply False.elim; apply n4; simp [shape4,matchesShape,paired,l,r]
  · apply False.elim; apply n5; simp [shape5,matchesShape,paired,l,r]
  · apply False.elim; apply n6; simp [shape6,matchesShape,paired,l,r]
  · apply False.elim; apply n7; simp [shape7,matchesShape,paired,l,r]
  · apply False.elim; apply n8; simp [shape8,matchesShape,paired,l,r]
  · apply False.elim; apply n9; simp [shape9,matchesShape,paired,l,r]
  · apply False.elim; apply n10; simp [shape10,matchesShape,paired,l,r]
  · rfl
end Cofinal.Tape.TM.StackVM
