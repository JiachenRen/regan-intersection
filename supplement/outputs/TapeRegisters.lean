import TapeStacks

/-! Register instructions compiled to conventional tape programs. No
transition directly accesses a subtree or manipulates multiple symbols. -/
namespace Cofinal.Tape.TM
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2500

def regs (a b : W) (t g : Nat) : Bank :=
  {a:=spell a,b:=spell b,f:=marks t,g:=marks g}
def tax (a b : W) (k : Nat) := 50*(sz a+sz b+k+1)
def unpack (i : Port) :=
  let reset := clear i ;;ₘ many i [zero,zero]
  inspect i reset reset reset (pop i)
def openPair (x : W) := spell (l x) ++ spell (r x)
theorem unpack_ok (A : Lang) (s : Bank) (i : Port) (x : W) (h : s.get i=spell x) :
    Step A (unpack i) s 0 (s.put i (openPair x)) (2*sz x+5) := by
  cases x with
  | u n =>
    have a := (clear_ok A s i h).andThen (many_ok A (s.put i []) i [zero,zero])
    simp only [read_same,rewrite_same,List.append_nil] at a
    have b : Step A (unpack i) s 0 (s.put i (openPair (u n))) (1+(2*(spell (u n)).length+2+3)) := by
      apply see h
      cases n with
      | zero => exact a
      | succ n =>
        rw [show spell (u (n+1)) = inc::spell (u n) by simp [spell,List.replicate_succ]]
        exact a
    exact b.weaken (by have := spell_length (u n); omega)
  | p a b =>
    have e : Step A (unpack i) s 0 (s.put i (openPair (p a b))) 2 := by
      apply see (t:=1) h
      exact del A s i (x:=node) (xs:=spell a++spell b) h
    exact e.weaken (by omega)

def swapAB : Code := drain 0 2 ;;ₘ drain 1 3 ;;ₘ drain 2 1 ;;ₘ drain 3 0
def embed (k : Nat) : Code := many 0 (node::spell (u k))
def downA : Code := unpack 0 ;;ₘ takeOne 0 2 4 ;;ₘ drain 2 1 ;;ₘ push 1 node
def downB : Code := unpack 0 ;;ₘ takeOne 0 2 4 ;;ₘ drain 0 3 ;;ₘ
  drain 3 1 ;;ₘ drain 2 0 ;;ₘ push 1 node
def upA : Code := unpack 1 ;;ₘ takeOne 1 2 4 ;;ₘ drain 2 0 ;;ₘ push 0 node
def upB : Code := unpack 1 ;;ₘ takeOne 1 2 4 ;;ₘ drain 0 3 ;;ₘ
  drain 2 0 ;;ₘ drain 3 0 ;;ₘ push 0 node
def dropA : Code := unpack 0 ;;ₘ takeOne 0 2 4 ;;ₘ clear 2

variable (A : Lang) (a b : W) (t g : Nat)
theorem swap_ok : Step A swapAB (regs a b t g) 0 (regs b a t g) (tax a b 0) := by
  let s := regs a b t g
  let r := {s with a:=[],c:=(spell a).reverse}
  let w := {r with b:=[],d:=(spell b).reverse}
  let v := {w with b:=spell a,c:=[]}
  have a1 := drain_ok A s (i:=0) (j:=2) (by decide) (xs:=spell a) rfl
  have a2 := drain_ok A r (i:=1) (j:=3) (by decide) (xs:=spell b) rfl
  have a3 := drain_ok A w (i:=2) (j:=1) (by decide) (xs:=(spell a).reverse) rfl
  have a4 := drain_ok A v (i:=3) (j:=0) (by decide) (xs:=(spell b).reverse) rfl
  change Step A _ _ _ ((s.put 0 []).put 2 ((spell a).reverse++[])) _ at a1
  change Step A _ _ _ ((r.put 1 []).put 3 ((spell b).reverse++[])) _ at a2
  change Step A _ _ _ ((w.put 2 []).put 1 ((spell a).reverse.reverse++[])) _ at a3
  change Step A _ _ _ ((v.put 3 []).put 0 ((spell b).reverse.reverse++[])) _ at a4
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a1 a2 a3 a4
  exact (a1.andThen (a2.andThen (a3.andThen a4))).weaken
    (by unfold tax; have := spell_length a; have := spell_length b; omega)

theorem embed_ok (k : Nat) : Step A (embed k) (regs a b t g) 0
    (regs (p (u k) a) b t g) (tax a b k) := by
  exact (many_ok A (regs a b t g) 0 (node::spell (u k))).weaken
    (by simp [tax,spell]; omega)

theorem take_empty (s : Bank) (i j k : Port) (x : W) (xs : Stack) (ij : i≠j)
    (ik : i≠k) (jk : j≠k) (hs : s.get i=spell x++xs) (hj : s.get j=[]) (hk : s.get k=[]) :
    Step A (takeOne i j k) s 0 ((s.put i xs).put j (spell x).reverse)
      (5*(spell x).length+3) := by
  simpa only [hj,List.append_nil] using take_ok A s ij ik jk x hs hk
theorem restore (s : Bank) (i j : Port) (xs ys : Stack) (ij : i≠j)
    (hs : s.get i=xs.reverse) (hj : s.get j=ys) :
    Step A (drain i j) s 0 ((s.put i []).put j (xs++ys)) (3*xs.length+2) := by
  simpa only [hj,List.reverse_reverse,List.length_reverse] using drain_ok A s ij hs
theorem restore_empty (s : Bank) (i j : Port) (xs : Stack) (ij : i≠j)
    (hs : s.get i=xs.reverse) (hj : s.get j=[]) :
    Step A (drain i j) s 0 ((s.put i []).put j xs) (3*xs.length+2) := by
  simpa only [List.append_nil] using restore A s i j xs [] ij hs hj
theorem rev_empty (s : Bank) (i j : Port) (xs : Stack) (ij : i≠j)
    (hs : s.get i=xs) (hj : s.get j=[]) :
    Step A (drain i j) s 0 ((s.put i []).put j xs.reverse) (3*xs.length+2) := by
  simpa only [hj,List.append_nil] using drain_ok A s ij hs
theorem downA_ok : Step A downA (regs a b t g) 0 (regs (r a) (p (l a) b) t g)
    (tax a b 0) := by
  let s := regs a b t g
  let w := {s with a:=spell (r a),c:=(spell (l a)).reverse}
  let v := {s with a:=spell (r a),b:=spell (l a)++spell b}
  have h := unpack_ok A s 0 a rfl
  have j := take_empty A (s.put 0 (openPair a)) 0 2 4 (l a) (spell (r a))
    (by decide) (by decide) (by decide) rfl rfl rfl
  have k := restore A w 2 1 (spell (l a)) (spell b) (by decide) rfl rfl
  exact (h.andThen (j.andThen (k.andThen (ins A v 1 node)))).weaken
    (by unfold tax; have := spell_length (l a); have := small a; omega)
theorem upA_ok : Step A upA (regs a b t g) 0 (regs (p (l b) a) (r b) t g)
    (tax a b 0) := by
  let s := regs a b t g
  let w := {s with b:=spell (r b),c:=(spell (l b)).reverse}
  let v := {s with b:=spell (r b),a:=spell (l b)++spell a}
  have h := unpack_ok A s 1 b rfl
  have j := take_empty A (s.put 1 (openPair b)) 1 2 4 (l b) (spell (r b))
    (by decide) (by decide) (by decide) rfl rfl rfl
  have k := restore A w 2 0 (spell (l b)) (spell a) (by decide) rfl rfl
  exact (h.andThen (j.andThen (k.andThen (ins A v 0 node)))).weaken
    (by unfold tax; have := spell_length (l b); have := small b; omega)


theorem downB_ok : Step A downB (regs a b t g) 0 (regs (l a) (p (r a) b) t g)
    (tax a b 0) := by
  let s := regs a b t g
  let w := {s with a:=spell (r a),c:=(spell (l a)).reverse}
  let v := {w with a:=[],d:=(spell (r a)).reverse}
  let z := {v with b:=spell (r a)++spell b,d:=[]}
  have h := unpack_ok A s 0 a rfl
  have j := take_empty A (s.put 0 (openPair a)) 0 2 4 (l a) (spell (r a))
    (by decide) (by decide) (by decide) rfl rfl rfl
  have k := rev_empty A w 0 3 (spell (r a)) (by decide) rfl rfl
  have m := restore A v 3 1 (spell (r a)) (spell b) (by decide) rfl rfl
  have n := restore_empty A z 2 0 (spell (l a)) (by decide) rfl rfl
  exact (h.andThen (j.andThen (k.andThen (m.andThen
    (n.andThen (ins A {s with a:=spell (l a),b:=spell (r a)++spell b} 1 node)))))).weaken
    (by unfold tax; have := spell_length (l a); have := spell_length (r a); have := small a; omega)
theorem upB_ok : Step A upB (regs a b t g) 0 (regs (p a (l b)) (r b) t g)
    (tax a b 0) := by
  let s := regs a b t g
  let w := {s with b:=spell (r b),c:=(spell (l b)).reverse}
  let v := {w with a:=[],d:=(spell a).reverse}
  let z := {v with a:=spell (l b),c:=[]}
  have h := unpack_ok A s 1 b rfl
  have j := take_empty A (s.put 1 (openPair b)) 1 2 4 (l b) (spell (r b))
    (by decide) (by decide) (by decide) rfl rfl rfl
  have k := rev_empty A w 0 3 (spell a) (by decide) rfl rfl
  have m := restore_empty A v 2 0 (spell (l b)) (by decide) rfl rfl
  have n := restore A z 3 0 (spell a) (spell (l b)) (by decide) rfl rfl
  exact (h.andThen (j.andThen (k.andThen (m.andThen
    (n.andThen (ins A {s with a:=spell a++spell (l b),b:=spell (r b)} 0 node)))))).weaken
    (by unfold tax; have := spell_length (l b); have := spell_length a; have := small b; omega)
theorem dropA_ok : Step A dropA (regs a b t g) 0 (regs (r a) b t g) (tax a b 0) := by
  let s := regs a b t g
  let w := {s with a:=spell (r a),c:=(spell (l a)).reverse}
  have h := unpack_ok A s 0 a rfl
  have j := take_empty A (s.put 0 (openPair a)) 0 2 4 (l a) (spell (r a))
    (by decide) (by decide) (by decide) rfl rfl rfl
  have k := clear_ok A w 2 (xs:=(spell (l a)).reverse) rfl
  exact (h.andThen (j.andThen k)).weaken
    (by rw [List.length_reverse]; unfold tax; have := spell_length (l a); have := small a; omega)

def atomize (i : Port) (z pos : Code) (n : Nat) :=
  inspect i (leave 0) z pos (clear i ;;ₘ many i (spell (u n)))
def minus : Code := atomize 0 (leave 0) (pop 0) 0
def plus : Code := atomize 0 (push 0 inc) (push 0 inc) 1
theorem inc_spell (n : Nat) : spell (u (n+1)) = inc :: spell (u n) := by
  simp [spell,List.replicate_succ]
theorem minus_ok : Step A minus (regs a b t g) 0 (regs (u (num a - 1)) b t g)
    (tax a b 0) := by
  let s := regs a b t g
  have e : s.get 0 = spell a := rfl
  cases a with
  | u n =>
    cases n with
    | zero =>
      have h : Step A minus (regs (u 0) b t g) 0 (regs (u 0) b t g) 2 :=
        see (t:=1) e (jump A _ 0)
      exact h.weaken (by unfold tax; omega)
    | succ n =>
      rw [inc_spell] at e
      have h : Step A minus (regs (u (n+1)) b t g) 0 (regs (u n) b t g) 2 :=
        see (t:=1) e (del A _ 0 e)
      exact h.weaken (by unfold tax; omega)
  | p x y =>
    have h : Step A minus (regs (p x y) b t g) 0 (regs (u 0) b t g)
        (1+(2*(spell (p x y)).length+2+2)) :=
      see e ((clear_ok A _ 0 e).andThen (many_ok A ((regs (p x y) b t g).put 0 []) 0 (spell (u 0))))
    exact h.weaken (by unfold tax; have := spell_length (p x y); omega)
theorem plus_ok : Step A plus (regs a b t g) 0 (regs (u (num a+1)) b t g) (tax a b 0) := by
  have e : (regs a b t g).get 0 = spell a := rfl
  cases a with
  | u n =>
    have h : Step A plus (regs (u n) b t g) 0 ((regs (u n) b t g).put 0 (inc::spell (u n))) 2 := by
      apply see (t:=1) e
      cases n with
      | zero => exact ins A _ 0 inc
      | succ n =>
        rw [inc_spell]
        have f := ins A (regs (u (n+1)) b t g) 0 inc
        rw [e,inc_spell] at f
        exact f
    rw [← inc_spell] at h
    exact h.weaken (by unfold tax; omega)
  | p x y =>
    have h : Step A plus (regs (p x y) b t g) 0 (regs (u 1) b t g)
        (1+(2*(spell (p x y)).length+2+3)) :=
      see e ((clear_ok A _ 0 e).andThen (many_ok A ((regs (p x y) b t g).put 0 []) 0 (spell (u 1))))
    exact h.weaken (by unfold tax; have := spell_length (p x y); omega)

def isZero : Code := inspect 0 (leave 0) (leave 1) (leave 0) (leave 0)
def isPair : Code := inspect 0 (leave 0) (leave 0) (leave 0) (leave 1)
def leftZero : Code :=
  inspect 0 (leave 1) (leave 1) (leave 1)
    (pop 0 ;;ₘ inspect 0 (push 0 node) (route (push 0 node) (fun _ => 1)) (push 0 node) (push 0 node))
theorem isZero_ok : Step A isZero (regs a b t g) (if a=u 0 then 1 else 0) (regs a b t g) 2 := by
  have e : (regs a b t g).get 0 = spell a := rfl
  apply see (t:=1) e
  match a with
  | u 0 => exact jump A _ 1
  | u (n+1) => rw [inc_spell]; exact jump A _ 0
  | p x y => exact jump A _ 0
theorem isPair_ok : Step A isPair (regs a b t g) (if a=p (l a) (r a) then 1 else 0)
    (regs a b t g) 2 := by
  have e : (regs a b t g).get 0 = spell a := rfl
  apply see (t:=1) e
  match a with
  | u 0 => exact jump A _ 0
  | u (n+1) => rw [inc_spell]; exact jump A _ 0
  | p x y => simp only [Cofinal.l,Cofinal.r,if_pos rfl]; exact jump A _ 1
theorem leftZero_ok : Step A leftZero (regs a b t g) (if l a=u 0 then 1 else 0)
    (regs a b t g) 4 := by
  have e : (regs a b t g).get 0 = spell a := rfl
  apply see (t:=3) e
  match a with
  | u 0 => exact (jump A _ 1).weaken (by decide)
  | u (n+1) => rw [inc_spell]; exact (jump A _ 1).weaken (by decide)
  | p x y =>
    let s := (regs (p x y) b t g).put 0 (spell x++spell y)
    have j := del A (regs (p x y) b t g) 0 (x:=node) (xs:=spell x++spell y) e
    apply j.andThen (l:=2)
    have hs : s.get 0 = spell x++spell y := rfl
    apply see (t:=1) hs
    have h := ins A s 0 node
    cases x with
    | u n =>
      cases n with
      | zero => exact h.route (b:=fun _ => 1)
      | succ n => rw [inc_spell]; exact h
    | p a' b' => exact h
end Cofinal.Tape.TM
