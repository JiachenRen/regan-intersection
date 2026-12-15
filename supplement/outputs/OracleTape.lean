import ReganComplete

/-! A finite-control oracle Turing machine with a one-way read-only input,
binary two-way work tapes and a fresh write-only query tape. A work tape
is represented by its reversed left half and remaining right half. The
right half starts with the scanned symbol. Missing cells are zero. -/
namespace Cofinal.Tape
open W
set_option autoImplicit false
set_option maxHeartbeats 600000

inductive Letter where | zero | inc | node
deriving DecidableEq
open Letter

def spell : W → List Letter
  | u i => List.replicate i inc ++ [zero]
  | p a b => node :: (spell a ++ spell b)
theorem spell_length (x : W) : (spell x).length + 1 = sz x := by
  induction x with
  | u n => simp [spell,sz]
  | p a b i j => simp only [spell,List.length_cons,List.length_append,sz]; omega

-- A query contains, in chronological order, the writeQuery tokens of a tree.
-- An ill-formed query receives zero. No decoding is performed by the TM.
def reduce : Letter → List W → Option (List W)
  | zero, xs => some (u 0 :: xs)
  | inc, u n :: xs => some (u (n+1) :: xs)
  | node, b :: a :: xs => some (p b a :: xs)
  | _,_ => none
def parse (s : List Letter) : Option (List W) :=
  s.foldl (fun a b => a.bind (reduce b)) (some [])
def writeQuery : W → List Letter
  | u i => zero :: List.replicate i inc
  | p a b => writeQuery b ++ writeQuery a ++ [node]
def answer (A : Lang) (s : List Letter) : Bool := match parse s with
  | some [x] => A x
  | _ => false

structure Cell where
  left : List Bool
  right : List Bool
def bit (s : List Bool) := s.headD false
def Cell.write (c : Cell) (v : Bool) : Cell := ⟨c.left,v::c.right.tail⟩
def Cell.east (c : Cell) : Cell := ⟨bit c.right :: c.left, c.right.tail⟩
def Cell.west (c : Cell) : Cell := ⟨c.left.tail, bit c.left :: c.right⟩
inductive Op (n : Nat) where
  | stop (v : Bool)
  | input (z i pair eof : Nat)
  | send (t : Letter) (j : Nat)
  | ask (yes no : Nat)
  | choose (j k : Nat)
  | scan (i : Fin n) (one nil : Nat)
  | put (i : Fin n) (v : Bool) (j : Nat)
  | left (i : Fin n) (j : Nat)
  | right (i : Fin n) (j : Nat)
structure State (n : Nat) where
  pc : Nat
  inp : List Letter
  query : List Letter
  work : Fin n → Cell
def start (n : Nat) (x : W) : State n := ⟨0,spell x,[],fun _ => ⟨[],[]⟩⟩
inductive Flow (α : Type) where
  | stop (v : Bool)
  | step (s : α)
  | fork (s t : α)

variable {n : Nat}
def modify (s : State n) (i : Fin n) (f : Cell → Cell) (j : Nat) : State n :=
  {s with pc := j, work := fun a => if a = i then f (s.work i) else s.work a}
def readInput (z i b e : Nat) : List Letter → Nat
  | [] => e
  | zero :: _ => z
  | inc :: _ => i
  | node :: _ => b
def tick (A : Lang) (s : State n) : Op n → Flow (State n)
  | .stop v => .stop v
  | .input z i b e => .step {s with pc := readInput z i b e s.inp, inp := s.inp.tail}
  | .send t j => .step {s with pc := j, query := s.query ++ [t]}
  | .ask j k => .step {s with pc := if answer A s.query then j else k, query := []}
  | .choose j k => .fork {s with pc := j} {s with pc := k}
  | .scan i j k => .step {s with pc := if bit (s.work i).right then j else k}
  | .put i v j => .step (modify s i (fun c => c.write v) j)
  | .left i j => .step (modify s i Cell.west j)
  | .right i j => .step (modify s i Cell.east j)
abbrev Machine (n : Nat) := List (Op n)
def instr (M : Machine n) (j : Nat) := M[j]?.getD (.stop false)

-- A witnessed total run. Fork in deterministic mode takes its first successor.
-- None means some enabled branch exceeded the permitted time.
def eval (M : Machine n) (A : Lang) (d : Bool) : Nat → State n → Option Bool
  | 0, _ => none
  | t+1,s =>
    match tick A s (instr M s.pc) with
    | .stop b => some b
    | .step next => eval M A d t next
    | .fork next v =>
      if d then (eval M A d t next).bind fun b => (eval M A d t v).map fun c => b || c
      else eval M A d t next
-- Materialize the recursion equations in the defining module. The two
-- independent compilers can then be replayed in the same environment.
theorem eval_expired (M : Machine n) (A : Lang) (d : Bool) (s : State n) :
    eval M A d 0 s = none := by rw [eval]
theorem eval_halted (M : Machine n) (A : Lang) (d : Bool) (s : State n) (b : Bool)
    (h : tick A s (instr M s.pc) = .stop b) (g : Nat) :
    eval M A d (g+1) s = some b := by rw [eval,h]

def Standard (A : Lang) (d : Bool) : Class := fun L =>
  ∃ (n : Nat) (M : Machine n) (k : Nat), ∀ x, eval M A d (sz x ^ k) (start n x) = some (L x)

-- Indexed code fragments for the two tree registers. The exit number
-- selects a statically resolved continuation. No oracle enters assembly.
abbrev Reg := W × W
structure Piece where
  len : Nat
  emit : Nat → (Nat → Nat) → Nat → W
def Fits (e : W) (pc : Nat) (f : Nat → Nat) (c : Piece) :=
  ∀ i < c.len, fetch (pc+i) e = c.emit pc f i
def R (e : W) (A : Lang) (d : Bool) (g pc : Nat) (s : Reg) :=
  raw d e A g pc s.1 s.2
def Pass (A : Lang) (c : Piece) (s : Reg) (o : Nat) (z : Reg) (t : Nat) :=
  ∀ e pc f, Fits e pc f c → ∀ d g, t ≤ g →
    ∃ h, g ≤ h + t ∧ R e A d g pc s = R e A d h (f o) z

def op (a j k : Nat) := p (u a) (p (u j) (u k))
def leave (j : Nat) : Piece := ⟨1,fun _ f _ => op 7 (f j) (f j)⟩
def seq (c b : Piece) : Piece :=
  ⟨c.len+b.len,fun pc f i =>
    if i < c.len then c.emit pc (fun _ => pc+c.len) i else b.emit (pc+c.len) f (i-c.len)⟩
infixr:65 " ;;ᵀ " => seq
def relabel (c : Piece) (b : Nat → Nat) : Piece :=
  ⟨c.len,fun pc f => c.emit pc (fun i => f (b i))⟩
def loop (c : Piece) : Piece :=
  ⟨c.len,fun pc f => c.emit pc (fun i => if i = 0 then pc else f (i-1))⟩
def branch (test : Nat) (a b : Piece) : Piece :=
  ⟨1+a.len+b.len,fun pc f i =>
    if i=0 then op test (pc+1) (pc+1+a.len) else
    if i-1<a.len then a.emit (pc+1) f (i-1) else b.emit (pc+1+a.len) f (i-1-a.len)⟩
def doOp (a : Nat) (k : Nat := 0) : Piece :=
  ⟨1,fun _ f _ => op a (f 0) k⟩

variable {A : Lang} {c b : Piece} {s z v : Reg} {o t j : Nat}
theorem Pass.le (h : Pass A c s o z t) {u : Nat} (l : t ≤ u) : Pass A c s o z u := by
  intro e pc f hf d g hg
  obtain ⟨r,p,q⟩ := h e pc f hf d g (by omega)
  exact ⟨r,by omega,q⟩
theorem Pass.exit (A : Lang) (s : Reg) (o : Nat) : Pass A (leave o) s o s 1 := by
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    exact ⟨g,Nat.le_refl _,by simp only [R,raw,k,leave,op,l,r,num,ite_self]⟩
theorem Pass.thenP (p : Pass A c s j z t) {u : Nat} (q : Pass A b z o v u) :
    Pass A (c ;;ᵀ b) s o v (t+u) := by
  intro e pc f hf d g hg
  have f1 : Fits e pc (fun _ => pc+c.len) c := by
    intro i hi; rw [hf _ (by change i < c.len+b.len; omega)]; simp [seq,hi]
  have f2 : Fits e (pc+c.len) f b := by
    intro i hi
    rw [Nat.add_assoc,hf _ (by change c.len+i < c.len+b.len; omega)]
    simp [seq]
  obtain ⟨r,k,l⟩ := p _ _ _ f1 d g (by omega)
  obtain ⟨a,k',l'⟩ := q _ _ _ f2 d r (by omega)
  exact ⟨a,by omega,l.trans l'⟩
theorem Pass.name (p : Pass A c s j z t) (f : Nat → Nat) :
    Pass A (relabel c f) s (f j) z t :=
  fun e pc g hf => p e pc (fun i => g (f i)) hf
theorem Pass.over (p : Pass A c s (j+1) z t) : Pass A (loop c) s j z t := by
  intro e pc f hf d g hg
  simpa using p e pc (fun i => if i = 0 then pc else f (i-1)) hf d g hg
theorem Pass.again (p : Pass A c s 0 z t) {u : Nat} (q : Pass A (loop c) z j v u) :
    Pass A (loop c) s j v (t+u) := by
  intro e pc f hf d g hg
  obtain ⟨r,k,l⟩ := p e pc (fun i => if i = 0 then pc else f (i-1)) hf d g (by omega)
  obtain ⟨a,k',l'⟩ := q e pc f hf d r (by omega)
  exact ⟨a,by omega,l.trans l'⟩


theorem swapR {x y : W} (h : Pass A c (y,x) o z t) :
    Pass A (doOp 2 0 ;;ᵀ c) (x,y) o z (t+1) := by
  rw [Nat.add_comm]
  apply Pass.thenP (j := 0) _ h
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,Nat.le_refl _,?_⟩
    unfold R; rw [raw,k]; rfl
theorem pushR {x y : W} {w : Nat} (h : Pass A c (p (u w) x,y) o z t) :
    Pass A (doOp 3 w ;;ᵀ c) (x,y) o z (t+1) := by
  rw [Nat.add_comm]
  apply Pass.thenP (j := 0) _ h
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,Nat.le_refl _,?_⟩
    unfold R; rw [raw,k]; rfl
theorem downR {x y : W} (h : Pass A c (r x,p (l x) y) o z t) :
    Pass A (doOp 4 0 ;;ᵀ c) (x,y) o z (t+1) := by
  rw [Nat.add_comm]
  apply Pass.thenP (j := 0) _ h
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,Nat.le_refl _,?_⟩
    unfold R; rw [raw,k]; rfl
theorem downL {x y : W} (h : Pass A c (l x,p (r x) y) o z t) :
    Pass A (doOp 5 0 ;;ᵀ c) (x,y) o z (t+1) := by
  rw [Nat.add_comm]
  apply Pass.thenP (j := 0) _ h
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,Nat.le_refl _,?_⟩
    unfold R; rw [raw,k]; rfl
theorem upR {x y : W} (h : Pass A c (p (l y) x,r y) o z t) :
    Pass A (doOp 6 0 ;;ᵀ c) (x,y) o z (t+1) := by
  rw [Nat.add_comm]
  apply Pass.thenP (j := 0) _ h
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,Nat.le_refl _,?_⟩
    unfold R; rw [raw,k]; rfl
theorem decR {x y : W} (h : Pass A c (u (num x - 1),y) o z t) :
    Pass A (doOp 11 0 ;;ᵀ c) (x,y) o z (t+1) := by
  rw [Nat.add_comm]
  apply Pass.thenP (j := 0) _ h
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,Nat.le_refl _,?_⟩
    unfold R; rw [raw,k]; rfl
theorem incR {x y : W} (h : Pass A c (u (num x + 1),y) o z t) :
    Pass A (doOp 12 0 ;;ᵀ c) (x,y) o z (t+1) := by
  rw [Nat.add_comm]
  apply Pass.thenP (j := 0) _ h
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,Nat.le_refl _,?_⟩
    unfold R; rw [raw,k]; rfl
theorem upL {x y : W} (h : Pass A c (p x (l y),r y) o z t) :
    Pass A (doOp 13 0 ;;ᵀ c) (x,y) o z (t+1) := by
  rw [Nat.add_comm]
  apply Pass.thenP (j := 0) _ h
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,Nat.le_refl _,?_⟩
    unfold R; rw [raw,k]; rfl
theorem dropR {x y : W} (h : Pass A c (r x,y) o z t) :
    Pass A (doOp 14 0 ;;ᵀ c) (x,y) o z (t+1) := by
  rw [Nat.add_comm]
  apply Pass.thenP (j := 0) _ h
  intro e pc f hf d g hg
  have k := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at k
  cases g with
  | zero => omega
  | succ g =>
    refine ⟨g,Nat.le_refl _,?_⟩
    unfold R; rw [raw,k]; rfl
def Test (j : Nat) (A : Lang) (x : W) (v : Bool) :=
  (j=7 ∧ decide (l x = u 0) = v) ∨ (j=8 ∧ A x = v) ∨
  (j=10 ∧ decide (x = u 0) = v) ∨ (j=15 ∧ decide (x = p (l x) (r x)) = v)
theorem testStep {e x y : W} {pc i k : Nat} {bit : Bool}
    (h : Test j A x bit) (p : fetch pc e = op j i k) (g : Nat) (d : Bool) :
    R e A d (g+1) pc (x,y) = R e A d g (if bit then i else k) (x,y) := by
  unfold R; rw [raw,p]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [op,l,r,num,decide_eq_true_eq]
theorem testY {x y : W} (h : Test j A x true) (a : Pass A c (x,y) o z t) :
    Pass A (branch j c b) (x,y) o z (t+1) := by
  intro e pc f hf d g hg
  have h0 := hf 0 (by simp [branch]; omega)
  simp only [Nat.add_zero,branch,if_true] at h0
  have fit : Fits e (pc+1) f c := by
    intro i hi
    rw [Nat.add_assoc,hf _ (by change 1+i<1+c.len+b.len; omega)]
    simp only [branch,if_neg (by omega : 1+i ≠ 0),show 1+i-1=i by omega,if_pos hi]
  cases g with
  | zero => omega
  | succ g =>
    obtain ⟨k,r,l⟩ := a _ _ _ fit d g (by omega)
    exact ⟨k,by omega,(testStep h h0 _ _).trans l⟩
theorem testN {x y : W} (h : Test j A x false) (a : Pass A b (x,y) o z t) :
    Pass A (branch j c b) (x,y) o z (t+1) := by
  intro e pc f hf d g hg
  have h0 := hf 0 (by simp [branch]; omega)
  simp only [Nat.add_zero,branch,if_true] at h0
  have fit : Fits e (pc+1+c.len) f b := by
    intro i hi
    rw [Nat.add_assoc pc 1 c.len,Nat.add_assoc,hf _ (by change 1+c.len+i<1+c.len+b.len; omega)]
    simp only [branch,if_neg (by omega : 1+c.len+i ≠ 0),show 1+c.len+i-1=c.len+i by omega,
      if_neg (by omega : ¬c.len+i < c.len),show c.len+i-c.len=i by omega]
    rw [Nat.add_assoc pc 1 c.len]
  cases g with
  | zero => omega
  | succ g =>
    obtain ⟨k,r,l⟩ := a _ _ _ fit d g (by omega)
    exact ⟨k,by omega,(testStep h h0 _ _).trans l⟩


-- A sentinel is on the context stack. Each suspended right subtree
-- is pushed with a one-marker. Zero is the terminator.
def station (w : W) := p (u 0) w
def spine (x y : W) := p (u 1) (p x y)
def plug (x : W) (xs : List W) := xs.foldl spine x
def forest : List W → W
  | [] => u 0
  | x :: xs => plug (station x) xs
def suspended : List W → W → W
  | [], q => p (u 0) q
  | x::xs,q => p (u 1) (p x (suspended xs q))
def enter : Piece := doOp 2 ;;ᵀ doOp 3 0 ;;ᵀ doOp 2 ;;ᵀ leave 0
def descend : Piece := loop (branch 7 (doOp 14 ;;ᵀ leave 1)
  (doOp 14 ;;ᵀ doOp 5 ;;ᵀ doOp 2 ;;ᵀ doOp 3 1 ;;ᵀ doOp 2 ;;ᵀ leave 0))
def ascend : Piece := loop (doOp 2 ;;ᵀ branch 7
  (doOp 14 ;;ᵀ doOp 2 ;;ᵀ leave 1)
  (doOp 14 ;;ᵀ doOp 2 ;;ᵀ doOp 13 ;;ᵀ doOp 3 1 ;;ᵀ leave 0))

theorem hd0 (x : W) (A : Lang) : Test 7 A (p (u 0) x) true := by simp [Test,l]
theorem hd1 (x : W) (A : Lang) : Test 7 A (p (u 1) x) false := by simp [Test,l]
theorem atom0 (A : Lang) : Test 10 A (u 0) true := by simp [Test]
theorem pairN (A : Lang) (x y : W) : Test 10 A (p x y) false := by simp [Test]
theorem testPair (A : Lang) (x y : W) : Test 15 A (p x y) true := by simp [Test,l,r]
theorem testAtom (A : Lang) (i : Nat) : Test 15 A (u i) false := by simp [Test,l,r]

theorem enter_ok (A : Lang) (x q : W) : Pass A enter (x,q) 0 (x,p (u 0) q) 4 := by
  apply swapR; apply pushR; apply swapR; exact Pass.exit _ _ _
theorem fromRight {p : List W → Prop} (xs : List W) (nil : p [])
    (snoc : ∀ xs y, p xs → p (xs ++ [y])) : p xs := by
  suffices ∀ ys, p (List.reverse ys) by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons a ys ih => rw [List.reverse_cons]; exact snoc _ _ ih
theorem desc_ok (A : Lang) (x : W) (xs : List W) (q : W) :
    Pass A descend (forest (x::xs),q) 0
      (x,xs.foldr (fun y t => p (u 1) (p y t)) q) (7*xs.length+3) := by
  induction xs using fromRight generalizing q with
  | nil =>
    apply Pass.over; apply testY (hd0 ..); apply dropR; exact Pass.exit _ _ _
  | snoc xs a ih =>
    simp only [forest,plug,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.foldr_append,List.foldr_cons,List.foldr_nil,List.length_append,List.length_singleton]
    rw [show 7*(xs.length+1)+3 = 7+(7*xs.length+3) by omega]
    refine Pass.again ?_ (ih (p (u 1) (p a q)))
    apply testN (hd1 ..); apply dropR; apply downL; apply swapR; apply pushR
    apply swapR; exact Pass.exit _ _ _
theorem asc_ok (A : Lang) (x q : W) (xs : List W) :
    Pass A ascend (x,suspended xs q) 0 (plug x xs,q) (7*xs.length+5) := by
  induction xs generalizing x with
  | nil =>
    apply Pass.over; apply swapR; apply testY (hd0 ..)
    apply dropR; apply swapR; exact Pass.exit _ _ _
  | cons a xs ih =>
    rw [List.length_cons,show 7*(xs.length+1)+5 = 7+(7*xs.length+5) by omega]
    refine Pass.again ?_ (ih (spine x a))
    apply swapR; apply testN (hd1 ..); apply dropR; apply swapR
    apply upL; apply pushR; exact Pass.exit _ _ _


theorem descent (A : Lang) (x : W) (xs : List W) (q : W) :
    Pass A (enter ;;ᵀ descend) (forest (x::xs),q) 0 (x,suspended xs q)
      (7*xs.length+7) := by
  have e : xs.foldr (fun y t => p (u 1) (p y t)) (p (u 0) q) = suspended xs q := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [suspended,List.foldr_cons,ih]
  rw [← e,show 7*xs.length+7=4+(7*xs.length+3) by omega]
  exact ((enter_ok _ _ _).thenP (desc_ok _ _ _ _))
def readLeaf : Piece := doOp 2 ;;ᵀ branch 7
  (doOp 14 ;;ᵀ doOp 2 ;;ᵀ leave 0)
  (doOp 14 ;;ᵀ doOp 2 ;;ᵀ doOp 13 ;;ᵀ ascend)
def readTip : Piece := branch 15
  (doOp 5 ;;ᵀ doOp 3 0 ;;ᵀ doOp 13 ;;ᵀ doOp 3 1 ;;ᵀ ascend ;;ᵀ leave 2)
  (branch 10 readLeaf (doOp 11 ;;ᵀ doOp 3 0 ;;ᵀ ascend ;;ᵀ leave 1))
def readPiece := branch 10 (leave 3) ((enter ;;ᵀ descend) ;;ᵀ readTip)
def letters (xs : List W) := xs.bind spell
def stepInput : List W → List W
  | [] => []
  | u 0::xs => xs
  | u (i+1)::xs => u i::xs
  | p a b::xs => a::b::xs
theorem letters_tail (xs : List W) : letters (stepInput xs) = (letters xs).tail := by
  match xs with
  | [] => rfl
  | u 0::xs => rfl
  | u (i+1)::xs => simp [letters,stepInput,spell,List.replicate_succ]
  | p a b::xs => simp [letters,stepInput,spell]
theorem nonempty (x : W) (xs : List W) : ∃ y z, forest (x::xs) = p y z := by
  induction xs using fromRight with
  | nil => exact ⟨_,_,rfl⟩
  | snoc xs y _ =>
    simp only [forest,plug,List.foldl_append,List.foldl_cons,List.foldl_nil,spine]
    exact ⟨_,_,rfl⟩
theorem readTip_ok (A : Lang) (x q : W) (xs : List W) :
    Pass A readTip (x,suspended xs q) (readInput 0 1 2 3 (letters (x::xs)))
      (forest (stepInput (x::xs)),q) (7*xs.length+13) := by
  match x with
  | u 0 =>
    apply testN (testAtom ..); apply testY (atom0 _); apply swapR
    cases xs with
    | nil =>
      apply testY (hd0 ..); apply dropR; apply swapR
      exact (Pass.exit _ _ _).le (by decide)
    | cons a xs =>
      apply testN (hd1 ..); apply dropR; apply swapR; apply upL
      exact (asc_ok A (station a) q xs).le (by rw [List.length_cons]; omega)
  | u (i+1) =>
    apply testN (testAtom ..); apply testN (by simp [Test])
    apply decR; apply pushR
    have e : readInput 0 1 2 3 (letters (u (i+1)::xs)) = 1 := by
      simp [letters,spell,List.replicate_succ,readInput]
    rw [e]
    exact ((asc_ok A (station (u i)) q xs).thenP (Pass.exit _ _ 1)).le (by omega)
  | p a b =>
    apply testY (testPair ..); apply downL; apply pushR; apply upL; apply pushR
    exact ((asc_ok A (spine (station a) b) q xs).thenP (Pass.exit _ _ 2)).le (by omega)
theorem read_ok (A : Lang) (xs : List W) (q : W) :
    Pass A readPiece (forest xs,q) (readInput 0 1 2 3 (letters xs))
      (forest (stepInput xs),q) (14*xs.length+21) := by
  cases xs with
  | nil =>
    apply testY (atom0 _)
    exact (Pass.exit _ _ _).le (by decide)
  | cons x xs =>
    obtain ⟨y,z,h⟩ := nonempty x xs
    apply testN (by rw [h]; exact pairN ..)
    exact ((descent A x xs q).thenP (readTip_ok A x q xs)).le (by rw [List.length_cons]; omega)


-- Query packets are built by shifting symbols and reducing postfix terms.
-- Invalid packets persist until the query instruction clears the tape.
def buffer : Option (List W) → W
  | none => u 1
  | some xs => forest xs
def clearB (j : Nat) := doOp 3 0 ;;ᵀ doOp 11 ;;ᵀ leave j
def poison := doOp 3 0 ;;ᵀ doOp 11 ;;ᵀ doOp 12 ;;ᵀ leave 0
theorem poison_ok (A : Lang) (x q : W) : Pass A poison (x,q) 0 (u 1,q) 4 := by
  apply pushR; apply decR; apply incR; exact Pass.exit _ _ _
theorem clear_ok (A : Lang) (x q : W) (i) : Pass A (clearB i) (x,q) i (u 0,q) 3 := by
  apply pushR; apply decR; exact Pass.exit _ _ _
def sendTip : Letter → Piece
  | zero => doOp 3 0 ;;ᵀ doOp 5 ;;ᵀ doOp 3 0 ;;ᵀ doOp 13 ;;ᵀ doOp 3 1 ;;ᵀ ascend
  | inc => branch 15 (ascend ;;ᵀ poison) (doOp 12 ;;ᵀ doOp 3 0 ;;ᵀ ascend)
  | node => doOp 2 ;;ᵀ branch 7 (doOp 14 ;;ᵀ doOp 2 ;;ᵀ poison)
    (doOp 14 ;;ᵀ doOp 2 ;;ᵀ doOp 13 ;;ᵀ doOp 3 0 ;;ᵀ ascend)
def sendPiece (t : Letter) : Piece :=
  branch 15 ((enter ;;ᵀ descend) ;;ᵀ sendTip t)
    (branch 10 (match t with | zero => doOp 3 0 ;;ᵀ leave 0 | _ => poison) (leave 0))
theorem sendTip_ok (A : Lang) (t : Letter) (x q : W) (xs : List W) :
    Pass A (sendTip t) (x,suspended xs q) 0 (buffer (reduce t (x::xs)),q)
      (7*xs.length+12) := by
  match t,x with
  | zero,x =>
    apply pushR; apply downL; apply pushR; apply upL; apply pushR
    exact (asc_ok A (spine (station (u 0)) x) q xs).le (by omega)
  | inc,u i =>
    apply testN (testAtom ..); apply incR; apply pushR
    exact (asc_ok A (station (u (i+1))) q xs).le (by omega)
  | inc,p a b =>
    apply testY (testPair ..)
    exact ((asc_ok _ _ _ _).thenP (poison_ok _ _ _)).le (by omega)
  | node,x =>
    apply swapR
    match xs with
    | [] =>
      apply testY (hd0 ..); apply dropR; apply swapR
      exact (poison_ok _ _ _).le (by decide)
    | y::ys =>
      apply testN (hd1 ..); apply dropR; apply swapR; apply upL; apply pushR
      exact (asc_ok A (station (p x y)) q ys).le (by rw [List.length_cons]; omega)
def width (xs : Option (List W)) := (xs.getD []).length
theorem emit_ok (A : Lang) (t : Letter) (xs : Option (List W)) (q : W) :
    Pass A (sendPiece t) (buffer xs,q) 0 (buffer (xs.bind (reduce t)),q)
      (14*width xs+21) := by
  match xs with
  | none =>
    apply testN (testAtom ..); apply testN (by simp [Test])
    exact (Pass.exit _ _ _).le (by decide)
  | some [] =>
    apply testN (testAtom ..); apply testY (atom0 _)
    cases t
    · apply pushR; exact (Pass.exit _ _ _).le (by decide)
    · exact (poison_ok _ _ _).le (by decide)
    · exact (poison_ok _ _ _).le (by decide)
  | some (x::xs) =>
    obtain ⟨y,z,h⟩ := nonempty x xs
    apply testY (by simp only [buffer,h]; exact testPair ..)
    exact ((descent A x xs q).thenP (sendTip_ok A t x q xs)).le
      (by simp [width]; omega)
def askPiece : Piece := branch 15 (branch 7
  (doOp 14 ;;ᵀ branch 8 (clearB 1) (clearB 0)) (clearB 0)) (clearB 0)
theorem many (x y : W) (xs : List W) : ∃ z, forest (x::y::xs) = p (u 1) z := by
  induction xs using fromRight with
  | nil => exact ⟨_,rfl⟩
  | snoc xs a _ =>
    simp only [forest,plug,List.foldl_cons,List.foldl_append,List.foldl_nil,spine]
    exact ⟨_,rfl⟩
def replyBit (A : Lang) : Option (List W) → Bool
  | some [x] => A x
  | _ => false
theorem ask_ok (A : Lang) (xs : Option (List W)) (q : W) :
    Pass A askPiece (buffer xs,q) (replyBit A xs).toNat (u 0,q) 7 := by
  match xs with
  | none | some [] =>
    apply testN (testAtom ..); exact (clear_ok _ _ _ _).le (by decide)
  | some [x] =>
    apply testY (testPair ..); apply testY (hd0 ..); apply dropR
    simp only [replyBit]
    cases h : A x
    · apply testN (by change Test 8 A x false; simp [Test,h])
      exact clear_ok _ _ _ _
    · apply testY (by change Test 8 A x true; simp [Test,h])
      exact clear_ok _ _ _ _
  | some (x::y::xs) =>
    obtain ⟨w,h⟩ := many x y xs
    simp only [buffer,h]
    apply testY (testPair ..); apply testN (hd1 ..)
    exact (clear_ok _ _ _ _).le (by decide)


theorem parseMore (s : List Letter) (t : Letter) :
    parse (s++[t]) = (parse s).bind (reduce t) := by simp [parse]
def total : List W → Nat
  | [] => 0
  | x::xs => sz x + total xs
theorem parseSize (s : List Letter) {xs : List W} (h : parse s = some xs) :
    total xs ≤ 2*s.length := by
  suffices ∀ w, ∀ ys, List.foldl (fun a b => Option.bind a (reduce b)) w s = some ys →
      total ys ≤ 2*s.length + total (w.getD []) by
    simpa only [Option.getD_some,total,Nat.add_zero] using this (some []) _ h
  clear h
  have step (v : Option (List W)) (l : Letter) :
      total ((v.bind (reduce l)).getD []) ≤ 2+total (v.getD []) := by
    match v,l with
    | none,_ => simp [total]
    | some vs,zero => simp [total,reduce,sz]
    | some [],inc | some (p _ _::_),inc | some [],node | some [_],node =>
      simp [reduce,total]
    | some (u i::vs),inc => simp [total,reduce,sz]; omega
    | some (x::y::vs),node => simp [total,reduce,sz]; omega
  induction s with
  | nil =>
    intro w ys hw; rw [List.foldl_nil] at hw; simp [hw]
  | cons a s ih =>
    intro w ys hw
    have h := ih (w.bind (reduce a)) ys hw
    rw [List.length_cons]
    have := step w a; omega
theorem width_ok (s : List Letter) : width (parse s) ≤ 2*s.length := by
  unfold width
  cases e : parse s with
  | none => simp
  | some xs =>
    have h : xs.length ≤ total xs := by
      clear e; induction xs with
      | nil => exact Nat.le_refl _
      | cons a _ ih => rw [List.length_cons,total]; have := two a; omega
    exact h.trans (parseSize s e)
theorem cutAnswer (s : List Letter) {g : Nat} (hg : 2*s.length ≤ g) :
    replyBit (cut g A) (parse s) = answer A s := by
  unfold answer
  cases h : parse s with
  | none => rfl
  | some xs =>
    match xs with
    | [] | _::_::_ => rfl
    | [x] =>
      have b := parseSize s h
      simp only [total,Nat.add_zero] at b
      exact if_pos (b.trans hg)
theorem writeQuery_ok (x : W) (xs : List W) :
    (writeQuery x).foldl (fun w a => Option.bind w (reduce a)) (some xs) = some (x::xs) := by
  induction x generalizing xs with
  | u n =>
    have it (k j : Nat) :
        (List.replicate k inc).foldl (fun w a => Option.bind w (reduce a)) (some (u j::xs)) =
          some (u (j+k)::xs) := by
      induction k generalizing j with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ,List.foldl_cons]
        simpa [reduce, Nat.add_comm, Nat.add_assoc,Nat.add_left_comm] using ih (j+1)
    change (List.replicate n inc).foldl (fun w a => Option.bind w (reduce a)) (some (u 0::xs)) = _
    simpa only [Nat.zero_add] using it n 0
  | p x y a b =>
    simp only [writeQuery,List.foldl_append,a,b,List.foldl_cons,List.foldl_nil]
    rfl
theorem canonical_answer (A : Lang) (x : W) : answer A (writeQuery x) = A x := by
  unfold answer parse; rw [writeQuery_ok]
theorem writeQuery_rev (x : W) : (spell x).reverse = writeQuery x := by
  induction x with
  | u i => simp [spell,writeQuery]
  | p a b ia ib => simp [spell,writeQuery,ia,ib]
theorem query_length (x : W) : (writeQuery x).length + 1 = sz x := by
  rw [← writeQuery_rev,List.length_reverse,spell_length]
end Cofinal.Tape
