import OracleTape

/-! Finite fragments of multitape Turing code. Every transition below is
implemented by a slot in a list of ordinary single-head instructions. -/
namespace Cofinal.Tape.TM
open W Letter
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n : Nat}
structure Block (n : Nat) where
  len : Nat
  emit : Nat → (Nat → Nat) → Nat → Op n

def At (M : Machine n) (pc : Nat) (f : Nat → Nat) (c : Block n) :=
  ∀ i < c.len, instr M (pc+i) = c.emit pc f i

def link (p q : Block n) (h : Nat → Nat → (Nat → Nat) → Nat) : Block n :=
  ⟨p.len+q.len, fun pc f i => if i < p.len then p.emit pc (fun j => h j (pc+p.len) f) i
    else q.emit (pc+p.len) f (i-p.len)⟩
variable {M : Machine n} {pc : Nat} {f : Nat → Nat} {c p q : Block n}
theorem At.prev {h} (H : At M pc f (link p q h)) :
    At M pc (fun j => h j (pc+p.len) f) p := by
  intro i hi
  have he := H i (Nat.lt_of_lt_of_le hi (Nat.le_add_right ..))
  simpa only [link,if_pos hi] using he
theorem At.next {h} (H : At M pc f (link p q h)) : At M (pc+p.len) f q := by
  intro i hi
  have he := H (p.len+i) (Nat.add_lt_add_left hi _)
  simpa only [link,if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,
    Nat.add_assoc] using he

def adjust (c : Block n) (h : Nat → (Nat → Nat) → Nat → Nat) : Block n :=
  ⟨c.len,fun a g => c.emit a (h a g)⟩
theorem At.under {h} (H : At M pc f (adjust c h)) : At M pc (h pc f) c := H

def chain (p q : Block n) := link p q (fun _ a _ => a)
infixr:65 " ;;ₘ " => chain
def cycle (p : Block n) := adjust p (fun pc f j => if j=0 then pc else f (j-1))
def route (p : Block n) (g : Nat → Nat) := adjust p (fun _ f j => f (g j))

-- Concatenation with multiple local successors. Each appended arm
-- resolves one more exit. Exits from an arm carry a separate offset.
def addArm (p q : Block n) (i : Nat) :=
  link p (route q (· + 4)) (fun j a f => if j=i then a else f j)
def select (p x y z w : Block n) :=
  route (addArm (addArm (addArm (addArm p x 0) y 1) z 2) w 3) (· - 4)

structure Data (n : Nat) where
  inp : List Letter
  query : List Letter
  tape : Fin n → List Letter
def high : Letter → Bool | zero => false | inc | node => true
def lowBit : Letter → Bool | inc => false | zero | node => true
def bits : List Letter → List Bool
  | [] => []
  | t::ts => high t :: lowBit t :: bits ts
def Zeros (z : List Bool) := ∀ b ∈ z, b = false
theorem Zeros.tail {z : List Bool} (h : Zeros z) : Zeros z.tail := by
  cases z with
  | nil => exact h
  | cons a l => exact fun b hb => h b (List.mem_cons_of_mem _ hb)
theorem Zeros.cons {z : List Bool} (h : Zeros z) : Zeros (false::z) := by
  intro b hb; rcases List.mem_cons.mp hb with e|e
  · exact e
  · exact h b e
theorem Zeros.bit0 {z : List Bool} (h : Zeros z) : bit z = false := by
  cases z with
  | nil => rfl
  | cons a l => exact h a (by simp)
def Holds (w : List Letter) (c : Cell) :=
  Zeros c.left ∧ ∃ z, Zeros z ∧ c.right = bits w ++ z
abbrev Store (n : Nat) := Fin n → Cell
def Represents (s : Data n) (v : Store n) := ∀ i, Holds (s.tape i) (v i)
def config (a : Nat) (s : Data n) (v : Store n) : State n := ⟨a,s.inp,s.query,v⟩

-- One unit pays for at most four conventional Turing instructions.
def Passes (A : Lang) (p : Block n) (s : Data n) (i : Nat) (z : Data n) (t : Nat) :=
  ∀ M pc f, At M pc f p → ∀ d v, Represents s v → ∀ g, 4*t ≤ g →
    ∃ h w, g ≤ h + 4*t ∧ Represents z w ∧
      eval M A d g (config pc s v) = eval M A d h (config (f i) z w)
variable {A : Lang} {s z y : Data n} {t l i j : Nat}

theorem Passes.weaken (a : Passes A p s i z t) (h : t ≤ l) : Passes A p s i z l := by
  intro M pc f H d v V g G
  obtain ⟨k,w,k1,k2,k3⟩ := a M pc f H d v V g (by omega)
  exact ⟨k,w,by omega,k2,k3⟩
theorem Passes.andThen (a : Passes A p s i z t) (b : Passes A q z j y l) :
    Passes A (p ;;ₘ q) s j y (t+l) := by
  intro M pc f H d v V g G
  obtain ⟨k,w,k1,k2,k3⟩ := a M pc _ (At.prev H) d v V g (by omega)
  obtain ⟨m,u',m1,m2,m3⟩ := b M _ f (At.next H) d w k2 k (by omega)
  exact ⟨m,u',by omega,m2,k3.trans m3⟩
theorem Passes.finish (a : Passes A p s (i+1) z t) : Passes A (cycle p) s i z t := by
  intro M pc f H d v V g G
  exact a M pc _ (At.under H) d v V g G
theorem Passes.more (a : Passes A p s 0 z t) (b : Passes A (cycle p) z j y l) :
    Passes A (cycle p) s j y (t+l) := by
  intro M pc f H d v V g G
  obtain ⟨k,w,k1,k2,k3⟩ := a M pc _ (At.under H) d v V g (by omega)
  obtain ⟨m,u',m1,m2,m3⟩ := b M pc f H d w k2 k (by omega)
  exact ⟨m,u',by omega,m2,k3.trans m3⟩
theorem Passes.route {b} (a : Passes A p s i z t) :
    Passes A (TM.route p b) s (b i) z t := by
  intro M pc f H d v V g G
  exact a M pc _ (At.under H) d v V g G
theorem Passes.arm (a : Passes A p s i z t) (b : Passes A q z j y l) :
    Passes A (addArm p q i) s (j+4) y (t+l) := by
  intro M pc f H d v V g G
  obtain ⟨k,w,k1,k2,k3⟩ := a M pc _ (At.prev H) d v V g (by omega)
  obtain ⟨m,u',m1,m2,m3⟩ := b M _ _ (At.under (At.next H)) d w k2 k (by omega)
  simp only [if_pos rfl] at k3
  exact ⟨m,u',by omega,m2,k3.trans m3⟩
theorem Passes.skip {k} (a : Passes A p s i z t) (ne : i ≠ k) :
    Passes A (addArm p q k) s i z t := by
  intro M pc f H d v V g G
  simpa only [if_neg ne] using a M pc _ (At.prev H) d v V g G

def arm (x a b w : Block n) : Nat → Block n
  | 0 => x | 1 => a | 2 => b | _ => w
theorem Passes.select {x a b w : Block n} (h : Passes A p s i z t) (hi : i < 4)
    (k : Passes A (TM.arm x a b w i) z j y l) : Passes A (TM.select p x a b w) s j y (t+l) := by
  unfold TM.select
  suffices Passes A (addArm (addArm (addArm (addArm p x 0) a 1) b 2) w 3) s (j+4) y (t+l) from
    this.route (b := (· - 4))
  match i with
  | 0 => exact (((h.arm (q:=x) k).skip (q:=a) (k:=1) (by omega)).skip (q:=b) (k:=2) (by omega)).skip (q:=w) (k:=3) (by omega)
  | 1 => exact (((h.skip (q:=x) (k:=0) (by decide)).arm (q:=a) k).skip (q:=b) (k:=2) (by omega)).skip (q:=w) (k:=3) (by omega)
  | 2 => exact (((h.skip (q:=x) (k:=0) (by decide)).skip (q:=a) (k:=1) (by decide)).arm (q:=b) k).skip (q:=w) (k:=3) (by omega)
  | 3 => exact (((h.skip (q:=x) (k:=0) (by decide)).skip (q:=a) (k:=1) (by decide)).skip (q:=b) (k:=2) (by decide)).arm (q:=w) k
  | i+4 => omega


def single (op : (Nat → Nat) → Op n) : Block n := ⟨1,fun _ f _ => op f⟩
-- A no-op uses a read of the current tape; it never moves a head.
def out (a : Fin n) (i : Nat) : Block n := single fun f => .scan a (f i) (f i)
def readIn : Block n := single fun f => .input (f 1) (f 2) (f 3) (f 0)
def send (x : Letter) : Block n := single fun f => .send x (f 0)
def ask : Block n := single fun f => .ask (f 1) (f 0)
def choose (i j : Nat) : Block n := single fun f => .choose (f i) (f j)
def stop (v : Bool) : Block n := single fun _ => .stop v
def idx : Option Letter → Nat
  | none => 0 | some zero => 1 | some inc => 2 | some node => 3
theorem idx_lt (a : Option Letter) : idx a < 4 := by
  match a with | none | some zero | some inc | some node => decide

theorem firstSlot {op : (Nat → Nat) → Op n} (H : At M pc f (single op)) :
    instr M pc = op f := H 0 (Nat.le_refl _)
theorem out_ok (A : Lang) (a : Fin n) (i : Nat) (s : Data n) :
    Passes A (out a i) s i s 1 := by
  intro M pc f H d v V g G
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,v,by omega,V,?_⟩
    rw [eval,show (config pc s v).pc = pc from rfl,firstSlot H]
    simp [tick,config]
theorem input_ok (A : Lang) (s : Data n) :
    Passes A readIn s (idx s.inp.head?) {s with inp:=s.inp.tail} 1 := by
  intro M pc f H d v V g G
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,v,by omega,V,?_⟩
    rw [eval,show (config pc s v).pc = pc from rfl,firstSlot H]
    match s with
    | ⟨[],_,_⟩ | ⟨zero::_,_,_⟩ | ⟨inc::_,_,_⟩ | ⟨node::_,_,_⟩ => rfl
theorem send_ok (A : Lang) (s : Data n) (x : Letter) :
    Passes A (send x) s 0 {s with query:=s.query++[x]} 1 := by
  intro M pc f H d v V g G
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,v,by omega,V,?_⟩
    rw [eval,show (config pc s v).pc = pc from rfl,firstSlot H]; rfl
theorem ask_ok (A : Lang) (s : Data n) :
    Passes A ask s (answer A s.query).toNat {s with query:=[]} 1 := by
  intro M pc f H d v V g G
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,v,by omega,V,?_⟩
    rw [eval,show (config pc s v).pc = pc from rfl,firstSlot H]
    simp only [tick,config]; split <;> rename_i e <;> simp_all only [Bool.not_eq_true] <;> rfl

-- A local calculation on one physical tape.
def Local (a : Fin n) (c : Block n) (x : Cell) (i : Nat) (y : Cell) (t : Nat) :=
  ∀ M pc f, At M pc f c → ∀ (A : Lang) d (s : Data n) v, v a = x →
    ∀ g, t ≤ g → eval M A d g (config pc s v) =
      eval M A d (g-t) (config (f i) s (Function.update v a y))
variable {a : Fin n} {X Y Z : Cell}
theorem Local.thenL (h : Local a p X i Y t) (k : Local a q Y j Z l) :
    Local a (p ;;ₘ q) X j Z (t+l) := by
  intro M pc f H A d s v V g G
  rw [h M pc _ (At.prev H) _ d s v V _ (by omega),
    k M _ f (At.next H) _ d s _ (Function.update_same ..) _ (by omega),
    Function.update_idem,Nat.sub_sub]
def Data.set (s : Data n) (a : Fin n) (w : List Letter) : Data n :=
  {s with tape:=Function.update s.tape a w}
theorem local_ok {w : List Letter} (A : Lang) (a : Fin n) (s : Data n) (h : t ≤ 4)
    (k : ∀ X, Holds (s.tape a) X → ∃ Y, Holds w Y ∧ Local a p X i Y t) :
    Passes A p s i (s.set a w) 1 := by
  intro M pc f H d v V g G
  obtain ⟨Y,Y1,Y2⟩ := k (v a) (V a)
  refine ⟨g-t,Function.update v a Y,by omega,?_,Y2 M pc f H A d s v rfl _ (by omega)⟩
  intro b
  by_cases e : b = a
  · subst b; simpa [Data.set] using Y1
  · simpa [Data.set,Function.update_noteq e] using V b
def east (a : Fin n) : Block n := single fun f => .right a (f 0)
def west (a : Fin n) : Block n := single fun f => .left a (f 0)
def put (a : Fin n) (b : Bool) : Block n := single fun f => .put a b (f 0)
theorem mod_eq (s : Data n) (v : Store n) (a : Fin n) (op : Cell → Cell) (pc j : Nat) :
    modify (config pc s v) a op j = config j s (Function.update v a (op (v a))) := by
  unfold modify config; congr 1
  funext b; simp only [Function.update_apply]
theorem east_ok (a : Fin n) (X : Cell) : Local a (east a) X 0 X.east 1 := by
  intro M pc f H A d s v V g G
  cases g with
  | zero => omega
  | succ g =>
    subst X
    rw [eval,show (config pc s v).pc = pc from rfl,firstSlot H]
    simp only [tick,mod_eq]; rfl
theorem west_ok (a : Fin n) (X : Cell) : Local a (west a) X 0 X.west 1 := by
  intro M pc f H A d s v V g G
  cases g with
  | zero => omega
  | succ g =>
    subst X
    rw [eval,show (config pc s v).pc = pc from rfl,firstSlot H]
    simp only [tick,mod_eq]; rfl
theorem put_ok (a : Fin n) (X : Cell) (b : Bool) : Local a (put a b) X 0 (X.write b) 1 := by
  intro M pc f H A d s v V g G
  cases g with
  | zero => omega
  | succ g =>
    subst X
    rw [eval,show (config pc s v).pc = pc from rfl,firstSlot H]
    simp only [tick,mod_eq]; rfl


def push (a : Fin n) (x : Letter) : Block n :=
  west a ;;ₘ put a (lowBit x) ;;ₘ west a ;;ₘ put a (high x)
def pop (a : Fin n) : Block n :=
  put a false ;;ₘ east a ;;ₘ put a false ;;ₘ east a
theorem push_ok (A : Lang) (s : Data n) (a : Fin n) (x : Letter) :
    Passes A (push a x) s 0 (s.set a (x::s.tape a)) 1 := by
  apply local_ok A a s (Nat.le_refl 4)
  intro X H
  refine ⟨_,?_,(west_ok a X).thenL ((put_ok a _ _).thenL ((west_ok a _).thenL (put_ok a _ _)))⟩
  obtain ⟨le,z,hz,e⟩ := H
  exact ⟨le.tail.tail,z,hz,by simp [Cell.west,Cell.write,bits,e]⟩
theorem pop_ok (A : Lang) (s : Data n) (a : Fin n) {x : Letter} {xs : List Letter}
    (h : s.tape a = x::xs) : Passes A (pop a) s 0 (s.set a xs) 1 := by
  apply local_ok A a s (Nat.le_refl 4)
  intro X H
  refine ⟨_,?_,(put_ok a X false).thenL ((east_ok a _).thenL
    ((put_ok a _ false).thenL (east_ok a _)))⟩
  obtain ⟨le,z,hz,e⟩ := H
  refine ⟨le.cons.cons,z,hz,?_⟩
  simp [Cell.east,Cell.write,bits,e,h]

def inspectBit (a : Fin n) (b c : Block n) : Block n :=
  adjust (link (link (single fun f => .scan a (f 1) (f 0)) (route b (·+2))
    (fun j pc f => if j=1 then pc else f j)) (route c (·+2))
    (fun j pc f => if j=0 then pc else f j)) (fun _ f j => f (j-2))
theorem Local.inspect (h : Local a (if bit X.right then p else q) X i Y t) :
    Local a (inspectBit a p q) X i Y (t+1) := by
  intro M pc f H A d s v V g G
  have R := (At.under H).next.under
  have L := (At.under H).prev.next.under
  have F := firstSlot (At.under H).prev.prev
  cases g with
  | zero => omega
  | succ g =>
    rw [eval,show (config pc s v).pc = pc from rfl,F]
    simp only [tick,config,V,if_pos rfl, Nat.succ_ne_zero, if_false,Nat.succ_sub_succ_eq_sub]
    split <;> rename_i e
    · rw [if_pos e] at h
      simpa only [config,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel] using
        h M _ _ L A d s v V g (by omega)
    · rw [if_neg e] at h
      exact h M _ _ R A d s v V g (by omega)
def peek (a : Fin n) : Block n :=
  let exitAt := fun i => route (west a) (fun _ => i)
  inspectBit a (east a ;;ₘ inspectBit a (exitAt 3) (exitAt 2))
    (east a ;;ₘ inspectBit a (exitAt 1) (exitAt 0))
theorem exitAt_ok (a : Fin n) (i : Nat) (X : Cell) :
    Local a (route (west a) (fun _ => i)) X i X.west 1 := by
  intro M pc f H
  exact west_ok _ _ M pc _ (At.under H)


theorem peek_local (a : Fin n) (X : Cell) :
    Local a (peek a) X (2*(bit X.right).toNat + (bit X.right.tail).toNat) X.east.west 4 := by
  apply Local.inspect (t:=3)
  cases bit X.right <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    apply (east_ok a X).thenL (l:=2) <;> apply Local.inspect (t:=1) <;>
    change Local a (if bit X.right.tail then _ else _) _ _ _ _ <;>
    cases bit X.right.tail <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    exact exitAt_ok _ _ _
theorem peek_ok (A : Lang) (s : Data n) (a : Fin n) :
    Passes A (peek a) s (idx (s.tape a).head?) s 1 := by
  have self : s.set a (s.tape a) = s := by simp [Data.set]
  suffices Passes A (peek a) s (idx (s.tape a).head?) (s.set a (s.tape a)) 1 by
    rwa [self] at this
  apply local_ok A a s (Nat.le_refl 4)
  intro X H
  obtain ⟨hl,z,hz,e⟩ := H
  refine ⟨X.east.west,⟨hl,?_⟩,?_⟩
  · cases hw : s.tape a with
    | nil =>
      simp only [hw,bits,List.nil_append] at e
      exact ⟨false::z.tail,hz.tail.cons,by simp only [bits,Cell.east,Cell.west,e,hz.bit0]; rfl⟩
    | cons x xs =>
      exact ⟨z,hz,by simp [Cell.east,Cell.west,e,hw,bits,bit]⟩
  · have eq : idx (s.tape a).head? = 2*(bit X.right).toNat + (bit X.right.tail).toNat := by
      rw [e]
      cases s.tape a with
      | nil => simp only [bits,List.nil_append,hz.bit0,hz.tail.bit0]; rfl
      | cons x xs => cases x <;> rfl
    rw [eq]
    exact peek_local a X
end Cofinal.Tape.TM
