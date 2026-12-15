import TapeStandard

/-! A finite-state adapter for conventional string machines. A delayed
input or output leaves the simulated program counter unchanged. One
extra binary tape supplies a scan that leaves all heads fixed. -/
namespace Cofinal.Tape.Port
open Letter
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {I Q : Type} {n : Nat}
abbrev Str := List Letter

inductive Read (I : Type)
  | take (f : Option Letter → I)
  | done (a : Option Letter) (i : I)
inductive Write (Q : Type)
  | more (a : Letter) (q : Q)
  | done (a : Option Letter) (q : Q)
inductive Test (Q : Type)
  | more (a : Letter) (q : Q)
  | ask (valid : Bool)

structure Adapter (I Q : Type) where
  startI : I
  startQ : Q
  input : I → Read I
  send : Q → Letter → Write Q
  ask : Q → Test Q

def add (xs : Str) : Option Letter → Str
  | none => xs
  | some a => xs ++ [a]

variable (D : Adapter I Q)
inductive Reads : I → Str → Option Letter → I → Str → Nat → Prop
  | done {i x a j} (h : D.input i = .done a j) : Reads i x a j x 1
  | take {i x a j y t f} (h : D.input i = .take f)
      (e : Reads (f x.head?) x.tail a j y t) : Reads i x a j y (t+1)
inductive Writes (a : Letter) : Q → Str → Q → Str → Nat → Prop
  | done {q x b r} (h : D.send q a = .done b r) : Writes a q x r (add x b) 1
  | more {q x r y t b p} (h : D.send q a = .more b p)
      (e : Writes a p (x++[b]) r y t) : Writes a q x r y (t+1)
inductive Asks (B : StringLang) : Q → Str → Bool → Nat → Prop
  | ask {q x valid} (h : D.ask q = .ask valid) : Asks B q x (valid && B x) 1
  | more {q x b t a p} (h : D.ask q = .more a p)
      (e : Asks B p (x++[a]) b t) : Asks B q x b (t+1)

structure Correct (A B : StringLang) (F : Str → Str) where
  ins : Str → I → Str → Prop
  outs : Str → Q → Str → Prop
  beginInput : ∀ x, ins (F x) D.startI x
  beginQuery : outs [] D.startQ []
  read : ∀ {x i y}, ins x i y → ∃ j z t, Reads D i y x.head? j z t ∧ t ≤ 6 ∧ ins x.tail j z
  write : ∀ {x q y}, outs x q y → ∀ a, ∃ r z t, Writes D a q y r z t ∧ t ≤ 6 ∧ outs (x++[a]) r z
  reply : ∀ {x q y}, outs x q y → ∃ t, Asks D B q y (A x) t ∧ t ≤ 6

def target (z i b e : Nat) : Option Letter → Nat
  | none => e | some zero => z | some inc => i | some node => b
theorem input_eq (z i b e : Nat) (xs : Str) :
    readInput z i b e xs = target z i b e xs.head? := by
  match xs with | [] | zero::_ | inc::_ | node::_ => rfl

def advance (r : Nat) : Option Letter → Op (n+1)
  | none => .scan 0 r r
  | some a => .send a r

abbrev PC (I Q : Type) := Nat → I → Q → Nat
def convert (f : PC I Q) (p : Nat) (i : I) (q : Q) : Op n → Op (n+1)
  | .input z a b e =>
    match D.input i with
    | .take g => .input (f p (g (some zero)) q) (f p (g (some inc)) q)
        (f p (g (some node)) q) (f p (g none) q)
    | .done t j => advance (f (target z a b e t) j q) none
  | .send a j =>
    match D.send q a with
    | .more b r => .send b (f p i r)
    | .done b r => advance (f j i r) b
  | .ask j k =>
    match D.ask q with
    | .more a r => .send a (f p i r)
    | .ask ok => .ask (f (if ok then j else k) i D.startQ) (f k i D.startQ)
  | .stop v => .stop v
  | .choose a b => .choose (f a i q) (f b i q)
  | .scan j a b => .scan j.succ (f a i q) (f b i q)
  | .put j v a => .put j.succ v (f a i q)
  | .left j a => .left j.succ (f a i q)
  | .right j a => .right j.succ (f a i q)

structure Linked (M : Machine n) (N : Machine (n+1)) (f : PC I Q) : Prop where
  first : f 0 D.startI D.startQ = 0
  slot : ∀ p i q, instr N (f p i q) = convert D f p i q (instr M p)

class Small (X : Type) where
  all : List X
  mem : ∀ x, x ∈ all

def pos {X : Type} [DecidableEq X] (x : X) : List X → Nat
  | [] => 0
  | y::ys => if x = y then 0 else pos x ys + 1
theorem at_pos {X : Type} [DecidableEq X] (x : X) (xs : List X) (h : x ∈ xs) :
    xs[pos x xs]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : x = y
    · subst y; simp [pos]
    · rw [pos,if_neg e,List.getElem?_cons_succ]; exact ih ((List.mem_cons.mp h).resolve_left e)

theorem link [Small I] [Small Q] [DecidableEq I] [DecidableEq Q] (M : Machine n) :
    ∃ N f, Linked D M N f := by
  let xs := (0,D.startI,D.startQ) :: (List.range (M.length+1)).bind
    (fun p => Small.all.bind (fun i : I => Small.all.map (fun q : Q => (p,i,q))))
  let f := fun p i q => pos (min p M.length,i,q) xs
  let make := fun v : Nat × I × Q => convert D f v.1 v.2.1 v.2.2 (instr M v.1)
  refine ⟨xs.map make,f,?_,?_⟩
  · simp [f,xs,pos]
  intro p i q
  have h : (min p M.length,i,q) ∈ xs := List.mem_cons_of_mem _ (List.mem_bind.mpr
    ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right p M.length)),
     List.mem_bind.mpr ⟨i,Small.mem _,List.mem_map.mpr ⟨q,Small.mem _,rfl⟩⟩⟩)
  unfold instr
  rw [List.getElem?_map,show f p i q = _ from rfl,at_pos _ xs h]
  change convert D f (min p M.length) i q (instr M (min p M.length)) = convert D f p i q (instr M p)
  rw [clamp]
  have eq : f (min p M.length) = f p := by simp [f,Nat.min_assoc]
  cases instr M p <;> simp only [convert,eq]

variable {D : Adapter I Q} {M : Machine n} {N : Machine (n+1)} {f : PC I Q}
    {i j : I} {q r : Q} {x y : Str} {t : Nat} {B : StringLang}

def pad (w : Fin n → Cell) : Fin (n+1) → Cell := Fin.cases ⟨[],[]⟩ w
theorem pad_update (w : Fin n → Cell) (a : Fin n) (g : Cell → Cell) :
    (fun b => if b = a.succ then g (pad w a.succ) else pad w b) =
      pad (fun b => if b = a then g (w a) else w b) := by
  funext b
  have ne : (0 : Fin (n+1)) ≠ a.succ := by intro h; have := congrArg Fin.val h; simp at this
  cases b using Fin.cases <;> simp [pad,ne]

theorem pad_put (w : Fin n → Cell) (a : Fin n) (v : Bool) :
    (fun b => if b = a.succ then (pad w a.succ).write v else pad w b) =
      pad (fun b => if b = a then (w a).write v else w b) :=
  pad_update w a (fun c => c.write v)

def atPC (f : PC I Q) (w : Fin n → Cell) (p : Nat) (i : I) (q : Q) (x y : Str) :
    State (n+1) := ⟨f p i q,x,y,pad w⟩

variable (h : Linked D M N f) (w : Fin n → Cell) (d : Bool) (c : Choices)
include h
theorem gets {a : Option Letter} (u : Reads D i x a j y t)
    {p l m b e : Nat} (ep : instr M p = .input l m b e) (B : StringLang) (q : Q) (s : Str)
    (g : Nat) :
    stringPath N B d (g+t) (atPC f w p i q x s) c =
      stringPath N B d g (atPC f w (target l m b e a) j q y s) c := by
  induction u with
  | @done i x a j e =>
    rw [stringPath,show (atPC f w p i q x s).pc = f p i q from rfl,h.slot,ep,convert,e]
    simp [advance,stringTick,tick,atPC]
  | @take i x a j y t k e _ ih =>
    rw [← Nat.add_assoc,stringPath,show (atPC f w p i q x s).pc = f p i q from rfl,h.slot,ep,convert,e]
    match x with
    | [] | zero::_ | inc::_ | node::_ => exact ih

theorem puts {a : Letter} (u : Writes D a q x r y t) {p l : Nat} (ep : instr M p = .send a l)
    (B : StringLang) (i : I) (s : Str) (g : Nat) :
    stringPath N B d (g+t) (atPC f w p i q s x) c =
      stringPath N B d g (atPC f w l i r s y) c := by
  induction u with
  | @done q x b r e =>
    rw [stringPath,show (atPC f w p i q s x).pc = f p i q from rfl,h.slot,ep,convert,e]
    cases b <;> simp [advance,add,stringTick,tick,atPC]
  | @more q x r y t b z e _ ih =>
    rw [← Nat.add_assoc,stringPath,show (atPC f w p i q s x).pc = f p i q from rfl,h.slot,ep,convert,e]
    exact ih

theorem asks {a : Bool} (u : Asks D B q x a t) {p l m : Nat} (ep : instr M p = .ask l m)
    (i : I) (s : Str) (g : Nat) :
    stringPath N B d (g+t) (atPC f w p i q s x) c =
      stringPath N B d g (atPC f w (if a then l else m) i D.startQ s []) c := by
  induction u with
  | @ask q x ok e =>
    rw [stringPath,show (atPC f w p i q s x).pc = f p i q from rfl,h.slot,ep,convert,e]
    cases ok <;> cases t : B x <;> simp [stringTick,atPC,t]
  | @more q x b t a z e _ ih =>
    rw [← Nat.add_assoc,stringPath,show (atPC f w p i q s x).pc = f p i q from rfl,h.slot,ep,convert,e]
    exact ih

theorem simulation {A : StringLang} {F : Str → Str} (C : Correct D A B F)
    (t : Nat) (v : Bool) (p : Nat) (u z : Str)
    (hi : C.ins u i x) (hq : C.outs z q y)
    (ok : stringPath M A d t ⟨p,u,z,w⟩ c = some v)
    (g : Nat) (hg : 6*t ≤ g) :
    stringPath N B d g (atPC f w p i q x y) c = some v := by
  induction t generalizing w p u z c i q x y g with
  | zero => cases ok
  | succ t ih =>
    rw [stringPath] at ok
    rw [Nat.mul_succ] at hg
    cases g with
    | zero => omega
    | succ g =>
    have st := h.slot p i q
    cases e : instr M p with
    | input l m b a =>
      obtain ⟨j,r,k,act,le,u'⟩ := C.read hi
      rw [show g+1 = g+1-k+k by omega,gets h w d c act e]
      simp only [stringTick,tick,input_eq, e] at ok
      exact ih w c _ _ _ u' hq ok _ (by omega)
    | send a l =>
      obtain ⟨r,s,k,act,le,z'⟩ := C.write hq a
      rw [show g+1 = g+1-k+k by omega,puts h w d c act e]
      simp only [e,stringTick,tick] at ok
      exact ih w c _ u _ hi z' ok _ (by omega)
    | ask l m =>
      obtain ⟨k,act,le⟩ := C.reply hq
      rw [show g+1 = g+1-k+k by omega,asks h w d c act e]
      simp only [e,stringTick] at ok
      exact ih w c _ u [] hi C.beginQuery ok _ (by omega)
    | stop a =>
      simp only [e,stringTick,tick] at ok
      rw [stringPath,show (atPC f w p i q x y).pc = f p i q from rfl,st,e]
      exact ok
    | choose a b =>
      rw [stringPath,show (atPC f w p i q x y).pc = f p i q from rfl,st,e]
      simp only [e,convert,stringTick,tick] at ok ⊢
      split at ok <;> rename_i hh <;> simp only [hh,↓reduceIte] <;>
        exact ih w (rest c) _ u z hi hq ok _ (by omega)
    | scan a l m =>
      rw [stringPath,show (atPC f w p i q x y).pc = f p i q from rfl,st,e]
      simp only [e,convert,stringTick,tick,atPC,pad,Fin.cases_succ,apply_ite (fun j => f j i q)] at ok ⊢
      split at ok <;> rename_i hh <;> simp only [hh,↓reduceIte] <;>
        exact ih w c _ u z hi hq ok _ (by omega)
    | put a b l | left a l | right a l =>
      rw [stringPath,show (atPC f w p i q x y).pc = f p i q from rfl,st,e]
      simp only [e,convert,stringTick,tick,modify,atPC,pad_update,pad_put] at ok ⊢
      exact ih _ c l u z hi hq ok g (by omega)

omit h in
theorem later (M : Machine n) (A : StringLang) (s : State n) {g : Nat} {v : Bool}
    (e : stringPath M A d t s c = some v) (le : t ≤ g) : stringPath M A d g s c = some v := by
  induction t generalizing g s c with
  | zero => cases e
  | succ t ih =>
    cases g with
    | zero => omega
    | succ g =>
      rw [stringPath] at e ⊢
      cases a : stringTick A s (instr M s.pc) <;> rw [a] at e
      · exact e
      · exact ih _ _ e (by omega)
      · exact ih _ _ e (by omega)

theorem transfer {A : StringLang} {F : Str → Str} (C : Correct D A B F)
    (xs : Str) (T G : Nat) (le : 6*T ≤ G) (v : Bool)
    (ok : stringPath M A d T (startString n (F xs)) c = some v) :
    stringPath N B d G (startString (n+1) xs) c = some v := by
  have z := simulation h (fun _ => ⟨[],[]⟩) d c C T v 0 _ _ (C.beginInput xs) C.beginQuery ok G le
  have e : pad (n:=n) (fun _ => ⟨[],[]⟩) = fun _ => ⟨[],[]⟩ := by
    funext i; cases i using Fin.cases <;> rfl
  simpa only [atPC,h.first,e,startString] using z

theorem decides {A L : StringLang} {F : Str → Str} (C : Correct D A B F)
    {a b a' b' : Nat} (ok : DecidesStrings M A d a b L)
    (le : ∀ xs, 6*(a*((F xs).length+1)^b) ≤ a'*(xs.length+1)^b') :
    DecidesStrings N B d a' b' (L ∘ F) := by
  intro xs
  let T := a*((F xs).length+1)^b
  let G := a'*(xs.length+1)^b'
  obtain ⟨all,accept⟩ := ok (F xs)
  have eq (r : Choices) : stringPath N B d G (startString (n+1) xs) r =
      stringPath M A d T (startString n (F xs)) r := by
    cases e : stringPath M A d T (startString n (F xs)) r with
    | none => exact False.elim (all r e)
    | some v => exact transfer h d r C xs _ _ (le xs) v e
  refine ⟨fun r => (eq r).symm ▸ all r,accept.trans ?_⟩
  constructor
  · rintro ⟨r,t,v⟩
    exact ⟨r,_,transfer h d r C xs t (6*t) (Nat.le_refl _) _ v⟩
  · rintro ⟨r,t,v⟩
    by_cases ht : t ≤ G
    · exact ⟨r,T,(eq r).symm.trans (later d r N B _ v ht)⟩
    cases e : stringPath M A d T (startString n (F xs)) r with
    | none => exact False.elim (all r e)
    | some z =>
      have e' := later d r N B _ ((eq r).trans e) (show G ≤ t by omega)
      exact ⟨r,T,e.trans (e'.symm.trans v)⟩

#print axioms simulation
#print axioms decides

end Cofinal.Tape.Port
