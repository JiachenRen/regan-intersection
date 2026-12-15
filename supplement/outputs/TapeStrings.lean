import TapeBranches

/-! The standard language is a set of finite strings. Validate all input
strings, including malformed ones, on the same eight binary work tapes.
During a right-to-left pass each pending tree requires one type marker. -/
namespace Cofinal.Tape.TM.Strings
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 1800000

def flagOf : W → Letter | u _ => zero | p _ _ => node
def state (xs ys : Stack) (z : List W) : Bank :=
  {a:=ys,b:=[zero],c:=xs,d:=z.map flagOf}
def nonempty (c : Code) := inspect 3 (leave 2) c c c
def endTest := nonempty (pop 3 ;;ₘ inspect 3 (leave 1) (leave 2) (leave 2) (leave 2))
def checkInc := inspect 3 (leave 2) (leave 0) (leave 2) (leave 2)
def checkNode := nonempty (pop 3 ;;ₘ nonempty (pop 3 ;;ₘ push 3 node))
def action : Letter → Code
  | zero => push 3 zero
  | inc => checkInc
  | node => checkNode
def token (x : Letter) := pop 2 ;;ₘ push 0 x ;;ₘ action x
def body := inspect 2 endTest (token zero) (token inc) (token node)

variable {A : Lang} {c : Code} {s v : Bank} {j t : Nat}
theorem marked {a : W} {zs : List W}
    (h : s.get 3 = (a::zs).map flagOf)
    (e : Step A c s j v t) : Step A (nonempty c) s j v (1+t) := by
  apply see h
  cases a <;> exact e
theorem unmarked (A : Lang) (s : Bank) (c : Code) (h : s.get 3 = []) :
    Step A (nonempty c) s 2 s 2 := see h (jump A s 2)

theorem body_token {x : Letter} {xs ys : Stack} {z : List W}
    (h : Step A (action x) (state xs (x::ys) z) j v t) :
    Step A body (state (x::xs) ys z) j v (1+(1+(1+t))) := by
  have e := (del A (state (x::xs) ys z) 2 (x:=x) (xs:=xs) rfl).andThen
    ((ins A (state xs ys z) 0 x).andThen h)
  apply see (s:=state (x::xs) ys z) (i:=2) (w:=x::xs) rfl
  cases x <;> exact e

theorem tick_valid (A : Lang) (x : Letter) (xs ys : Stack) (z z' : List W)
    (ok : reduce x z = some z') :
    Step A body (state (x::xs) ys z) 0 (state xs (x::ys) z') 9 := by
  match x,z with
  | zero,z =>
    change some (u 0::z) = some z' at ok
    obtain rfl := Option.some.inj ok
    exact (body_token (ins A (state xs (zero::ys) z) 3 zero)).weaken (by decide)
  | inc,u n::z =>
    change some (u (n+1)::z) = some z' at ok
    obtain rfl := Option.some.inj ok
    have h : Step A checkInc (state xs (inc::ys) (u n::z)) 0 (state xs (inc::ys) (u (n+1)::z)) 2 :=
      see (s:=state xs (inc::ys) (u n::z)) (i:=3) (w:=zero::z.map flagOf) rfl (jump A _ 0)
    exact (body_token (x:=inc) h).weaken (by decide)
  | node,a::b::z =>
    change some (p a b::z) = some z' at ok
    obtain rfl := Option.some.inj ok
    let f := fun q => state xs (node::ys) q
    have c := (del A (f (b::z)) 3 (x:=flagOf b) (xs:=z.map flagOf) rfl).andThen (ins A (f z) 3 node)
    have d := (del A (f (a::b::z)) 3 (x:=flagOf a) (xs:=(b::z).map flagOf) rfl).andThen
      (marked (a:=b) (zs:=z) rfl c)
    have h := marked (s:=f (a::b::z)) (a:=a) (zs:=b::z) rfl d
    exact (body_token (x:=node) h).weaken (by decide)
  | inc,[] | inc,p _ _::_ | node,[] | node,[_] => cases ok

theorem tick_error (A : Lang) (x : Letter) (xs ys : Stack) (z : List W) (e : reduce x z = none) :
    ∃ v, Step A body (state (x::xs) ys z) 2 v 9 := by
  match x,z with
  | zero,_ | inc,u _::_ | node,_::_::_ => cases e
  | inc,[] =>
    have h : Step A checkInc (state xs (inc::ys) []) 2 (state xs (inc::ys) []) 2 :=
      see (s:=state xs (inc::ys) []) (i:=3) (w:=[]) rfl (jump A _ 2)
    exact ⟨_,(body_token (x:=inc) h).weaken (by decide)⟩
  | inc,p a b::z =>
    let s := state xs (inc::ys) (p a b::z)
    have h : Step A checkInc s 2 s 2 := see (s:=s) (i:=3) (w:=node::z.map flagOf) rfl (jump A _ 2)
    exact ⟨_,(body_token (x:=inc) h).weaken (by decide)⟩
  | node,[] =>
    have h : Step A checkNode (state xs (node::ys) []) 2 (state xs (node::ys) []) 2 :=
      unmarked A _ _ rfl
    exact ⟨_,(body_token (x:=node) h).weaken (by decide)⟩
  | node,[a] =>
    let s := state xs (node::ys) [a]
    have h := (del A s 3 (x:=flagOf a) (xs:=[]) rfl).andThen
      (unmarked A (state xs (node::ys) []) (pop 3 ;;ₘ push 3 node) rfl)
    exact ⟨_,(body_token (x:=node) (marked (s:=s) (a:=a) (zs:=[]) rfl h)).weaken (by decide)⟩


def parseFrom (xs : Stack) (s : Option (List W)) : Option (List W) :=
  xs.foldl (fun a b => a.bind (reduce b)) s
theorem from_none (xs : Stack) : parseFrom xs none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ h => exact h
def singleton (s : Option (List W)) := match s with
  | some [_] => 0
  | _ => 1
theorem singleton_iff (s : Option (List W)) : singleton s = 0 ↔ ∃ x, s = some [x] := by
  match s with
  | none | some [] | some [_] | some (_::_::_) => simp [singleton]

theorem end_ok (A : Lang) (ys : Stack) (z : List W) :
    ∃ v, Step A (cycle body) (state [] ys z) (singleton (some z)) v 9 ∧
      (singleton (some z)=0 → v=state [] ys []) := by
  have finish {n m : Nat} {v : Bank} (b : Step A endTest (state [] ys z) (n+1) v m) (le : 1+m ≤ 9) :
      Step A (cycle body) (state [] ys z) n v 9 := by
    apply Passes.weaken _ le
    apply Passes.finish
    exact see (s:=state [] ys z) (i:=2) (w:=[]) rfl b
  match z with
  | [] =>
    exact ⟨_,finish (unmarked A _ _ rfl) (by decide),fun h => by cases h⟩
  | a::z =>
    let test := inspect 3 (leave 1) (leave 2) (leave 2) (leave 2)
    have test_ok : Step A test (state [] ys z) (singleton (some (a::z))+1) (state [] ys z) 2 := by
      apply see (t:=1) (s:=state [] ys z) (i:=3) (w:=z.map flagOf) rfl
      cases z with
      | nil => exact jump A _ 1
      | cons x xs => cases x <;> exact jump A _ 2
    have e := (del A (state [] ys (a::z)) 3 (x:=flagOf a) (xs:=z.map flagOf) rfl).andThen test_ok
    refine ⟨_,finish (marked (s:=state [] ys (a::z)) (a:=a) (zs:=z) rfl e) (by decide),?_⟩
    intro t; cases z
    · rfl
    · cases t

theorem check_trace (A : Lang) (xs ys : Stack) (z : List W) :
    ∃ v, Step A (cycle body) (state xs ys z) (singleton (parseFrom xs (some z))) v (9*xs.length+9) ∧
      (singleton (parseFrom xs (some z))=0 → v=state [] (xs.reverse++ys) []) := by
  induction xs generalizing ys z with
  | nil => exact end_ok A ys z
  | cons x xs ih =>
    rw [show parseFrom (x::xs) (some z) = parseFrom xs (reduce x z) from rfl]
    cases h : reduce x z with
    | none =>
      rw [from_none]
      obtain ⟨v,hv⟩ := tick_error A x xs ys z h
      exact ⟨v,(hv.finish (i:=1)).weaken (by omega),fun h => by cases h⟩
    | some z' =>
      obtain ⟨v,hv,ok⟩ := ih (x::ys) z'
      refine ⟨v,((tick_valid A x xs ys z z' h).more hv).weaken (by rw [List.length_cons];omega),?_⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ok

def validate : Code := push 7 zero ;;ₘ cycle inputBody ;;ₘ clear 7 ;;ₘ push 1 zero ;;ₘ cycle body
def initialBank (xs : Stack) : Bank := {input:=xs}
def loaded (xs : Stack) := state [] xs []
theorem validate_ok (A : Lang) (xs : Stack) :
    ∃ v, Step A validate (initialBank xs) (singleton (parse xs.reverse)) v (14*xs.length+18) ∧
      (singleton (parse xs.reverse)=0 → v=loaded xs) := by
  have h := ins A (initialBank xs) 7 zero
  have e := read_ok A xs []
  rw [List.nil_append] at e
  have j := clear_ok A (loading [] xs) 7 (xs:=marks (xs.length+1)) rfl
  have k := ins A ({c:=xs.reverse} : Bank) 1 zero
  obtain ⟨v,w,q⟩ := check_trace A xs.reverse [] []
  rw [List.reverse_reverse,List.append_nil] at q
  refine ⟨v,(h.andThen (e.andThen (j.andThen (k.andThen w)))).weaken ?_,q⟩
  rw [marks_len,List.length_reverse];omega

theorem accepted_input (s : Stack) : singleton (parse s.reverse) = 0 ↔ ∃ x, s = spell x := by
  rw [singleton_iff]
  apply exists_congr
  intro x
  rw [single_code,← writeQuery_rev]
  exact ⟨fun e => by simpa using congrArg List.reverse e,fun e => congrArg List.reverse e⟩

#print axioms validate_ok
#print axioms accepted_input
end Cofinal.Tape.TM.Strings
