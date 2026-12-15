import OracleTape

namespace Cofinal.Tape
open W
set_option autoImplicit false
set_option maxHeartbeats 700000

-- Four local exits suffice, one for each input symbol and EOF.
def restore (c : Piece) (k : Nat) : Piece :=
  ⟨c.len + 4, fun pc f i =>
    if i < c.len then c.emit pc (fun a => pc+c.len+a) i
    else op k (f (i-c.len)) 0⟩
def focusL (c : Piece) := doOp 5 ;;ᵀ restore c 13
def focusR (c : Piece) := doOp 4 ;;ᵀ restore c 6
def locate : Nat → Piece → Piece
  | 0, c => focusL c
  | i+1, c => focusR (locate i c)
def Works (A : Lang) (c : Piece) (x : W) (o : Nat) (y : W) (t : Nat) :=
  ∀ q, Pass A c (x,q) o (y,q) t

variable {A : Lang} {c b : Piece} {x y z : W} {o t j k : Nat} {n : Nat}
theorem Pass.restoreAt {s v w : Reg} (h : Pass A c s o v t) (ho : o < 4)
    (q : Pass A (doOp k) v 0 w 1) : Pass A (restore c k) s o w (t+1) := by
  intro e pc f hf d g hg
  have hf1 : Fits e pc (fun i => pc+c.len+i) c := by
    intro i hi; rw [hf _ (by change i < c.len+4; omega)]
    simp only [restore,if_pos hi]
  have hf2 : Fits e (pc+c.len+o) (fun _ => f o) (doOp k) := by
    intro i hi
    have zi : i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    rw [Nat.add_zero,Nat.add_assoc,hf _ (by change c.len+o<c.len+4; omega)]
    simp [restore,doOp]
  obtain ⟨r,a,f1⟩ := h _ _ _ hf1 d g (by omega)
  obtain ⟨m,i,f2⟩ := q _ _ _ hf2 d r (by omega)
  exact ⟨m,by omega,f1.trans f2⟩

theorem Works.liftL (h : Works A c x o y t) (ho : o < 4) (v : W) :
    Works A (focusL c) (p x v) o (p y v) (t+2) := by
  intro q; apply downL
  refine (h (p v q)).restoreAt ho ?_
  intro e pc f hf d g hg
  have eq := hf 0 (Nat.le_refl 1); rw [Nat.add_zero] at eq
  cases g with
  | zero => omega
  | succ g => refine ⟨g,Nat.le_refl _,?_⟩; unfold R; rw [raw,eq]; rfl
theorem Works.liftR (h : Works A c x o y t) (ho : o < 4) (v : W) :
    Works A (focusR c) (p v x) o (p v y) (t+2) := by
  intro q; apply downR
  refine (h (p v q)).restoreAt ho ?_
  intro e pc f hf d g hg
  have eq := hf 0 (Nat.le_refl 1); rw [Nat.add_zero] at eq
  cases g with
  | zero => omega
  | succ g => refine ⟨g,Nat.le_refl _,?_⟩; unfold R; rw [raw,eq]; rfl
theorem Works.more (h : Works A c x o y t) (le : t ≤ k) : Works A c x o y k :=
  fun q => (h q).le le
theorem Works.rename (h : Works A c x o y t) (f : Nat → Nat) :
    Works A (relabel c f) x (f o) y t := fun q => (h q).name f
theorem Works.andThen (h : Works A c x j y t) (g : Works A b y o z k) :
    Works A (c ;;ᵀ b) x o z (t+k) := fun q => (h q).thenP (g q)

def boxes : Nat → (Nat → W) → W
  | 0,_ => u 0
  | n+1,f => p (f 0) (boxes n (fun i => f (i+1)))
theorem Works.locateAt {f g : Nat → W} {i : Nat} (h : Works A c (f i) o (g i) t)
    (ho : o < 4) (hi : i < n) (hs : ∀ a, a ≠ i → f a = g a) :
    Works A (locate i c) (boxes n f) o (boxes n g) (t+2*(i+1)) := by
  induction i generalizing f g n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have eq : (fun j => f (j+1)) = (fun j => g (j+1)) := funext fun j => hs _ (by omega)
      rw [boxes,boxes,eq]
      exact h.liftL ho _
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [boxes,boxes,hs 0 (by omega),show t+2*(i+1+1)=t+2*(i+1)+2 by omega]
      exact (ih (f := fun a => f (a+1)) (g := fun a => g (a+1)) h
        (by omega : i<n) (fun a ha => hs _ (by omega))).liftR ho _

def stack : List Bool → W
  | [] => u 0
  | v::s => p (u v.toNat) (stack s)
def pairCell (c : Cell) := p (stack c.left) (stack c.right)
def slot (w : Fin n → Cell) (i : Nat) := if h : i<n then pairCell (w ⟨i,h⟩) else u 0
def bank (w : Fin n → Cell) := boxes n (slot w)
def takeBit := branch 7 (leave 0) (leave 1)
def rmBit := doOp 14 ;;ᵀ leave 0
def addBit (v : Bool) := doOp 3 v.toNat ;;ᵀ leave 0
theorem read_bit (A : Lang) (s : List Bool) :
    Works A takeBit (stack s) (bit s).toNat (stack s) 2 := by
  intro q
  match s with
  | [] => apply testY (by simp [Test,stack,l]); exact Pass.exit _ _ _
  | false::_ => apply testY (hd0 ..); exact Pass.exit _ _ _
  | true::_ => apply testN (hd1 ..); exact Pass.exit _ _ _
theorem rm_bit (A : Lang) (s : List Bool) :
    Works A rmBit (stack s) 0 (stack s.tail) 2 := by
  intro q; apply dropR; cases s <;> exact Pass.exit _ _ _
theorem add_bit (A : Lang) (v : Bool) (s : List Bool) :
    Works A (addBit v) (stack s) 0 (stack (v::s)) 2 := by
  intro q; apply pushR; exact Pass.exit _ _ _


def dispatch (c a b : Piece) : Piece :=
  ⟨c.len + (a.len+b.len), fun pc f i =>
    if i<c.len then c.emit pc (fun j => if j=0 then pc+c.len else pc+c.len+a.len) i
    else if i-c.len<a.len then a.emit (pc+c.len) f (i-c.len)
    else b.emit (pc+c.len+a.len) f (i-c.len-a.len)⟩
theorem Works.byBit {a : Bool} {f : Bool → Piece}
    (h : Works A c x a.toNat y t) (e : Works A (f a) y o z k) :
    Works A (dispatch c (f false) (f true)) x o z (t+k) := by
  intro q E pc g hf d gas hg
  have f0 : Fits E pc (fun j => if j=0 then pc+c.len else pc+c.len+(f false).len) c := by
    intro i hi
    rw [hf _ (by unfold dispatch; dsimp; omega)]
    simp only [dispatch,if_pos hi]
  obtain ⟨r,hr,t1⟩ := h q _ _ _ f0 d gas (by omega)
  have fx : Fits E (if a.toNat=0 then pc+c.len else pc+c.len+(f false).len) g (f a) := by
    intro i hi
    cases a with
    | false =>
      simp only [Bool.toNat_false,if_true]
      rw [Nat.add_assoc,hf _ (by change c.len+i<c.len+((f false).len+(f true).len); omega)]
      simp [dispatch,hi]
    | true =>
      simp only [Bool.toNat_true,if_neg (by decide : ¬1=0)]
      rw [show pc+c.len+(f false).len+i=pc+(c.len+(f false).len+i) by omega,
        hf _ (by change c.len+(f false).len+i<c.len+((f false).len+(f true).len); omega)]
      simp only [dispatch,if_neg (by omega : ¬c.len+(f false).len+i<c.len),
        show c.len+(f false).len+i-c.len=(f false).len+i by omega,
        if_neg (by omega : ¬(f false).len+i<(f false).len),
        show (f false).len+i-(f false).len=i by omega]
  obtain ⟨m,hm,t2⟩ := e q _ _ _ fx d r (by omega)
  exact ⟨m,by omega,t1.trans t2⟩

def cellRead := focusR takeBit
def cellPut (v : Bool) := focusR (rmBit ;;ᵀ addBit v)
def shiftE (v : Bool) := focusR rmBit ;;ᵀ focusL (addBit v)
def shiftW (v : Bool) := focusL rmBit ;;ᵀ focusR (addBit v)
def eastCode := dispatch cellRead (shiftE false) (shiftE true)
def westCode := dispatch (focusL takeBit) (shiftW false) (shiftW true)
theorem cell_read (A : Lang) (a : Cell) :
    Works A cellRead (pairCell a) (bit a.right).toNat (pairCell a) 4 :=
  (read_bit _ _).liftR (by cases bit a.right <;> decide) _
theorem cell_put (A : Lang) (a : Cell) (v : Bool) :
    Works A (cellPut v) (pairCell a) 0 (pairCell (a.write v)) 6 :=
  ((rm_bit _ _).andThen (add_bit _ _ _)).liftR (by decide) _
theorem cell_east (A : Lang) (a : Cell) :
    Works A eastCode (pairCell a) 0 (pairCell a.east) 12 := by
  apply Works.byBit (k := 8) (f := shiftE) (cell_read A a)
  exact ((rm_bit _ a.right).liftR (by decide) _).andThen
    ((add_bit _ _ _).liftL (by decide) _)
theorem cell_west (A : Lang) (a : Cell) :
    Works A westCode (pairCell a) 0 (pairCell a.west) 12 := by
  apply Works.byBit (k := 8) (f := shiftW) ((read_bit A a.left).liftL (by cases bit a.left <;> decide) _)
  exact ((rm_bit _ a.left).liftL (by decide) _).andThen
    ((add_bit _ _ _).liftR (by decide) _)
theorem bank_apply {i : Fin n} {w w' : Fin n → Cell}
    (h : Works A c (pairCell (w i)) o (pairCell (w' i)) t)
    (ho : o<4) (same : ∀ j, j≠i → w j=w' j) :
    Works A (locate i.val c) (bank w) o (bank w') (t+2*(i.val+1)) := by
  unfold bank
  refine Works.locateAt ?_ ho i.isLt ?_
  · simpa [slot,i.isLt] using h
  intro a ha; unfold slot; split
  · rename_i hl
    rw [same ⟨a,hl⟩ (by intro e; exact ha (congrArg Fin.val e))]
  · rfl


def dataW (s : State n) (xs : List W) :=
  p (forest xs) (p (buffer (parse s.query)) (bank s.work))
def workAt (i : Fin n) (c : Piece) := focusR (focusR (locate i.val c))
def dest (z i b e : Nat) : Nat → Nat
  | 0 => z
  | 1 => i
  | 2 => b
  | _ => e
def finish (v : Bool) : Piece := ⟨1,fun _ _ _ => op v.toNat 0 0⟩
def decideBit (j k i : Nat) := if i=0 then k else j
def forkP (a b : Nat) : Piece := ⟨1,fun _ f _ => op 9 (f a) (f b)⟩
def compile : Op n → Piece
  | .stop v => finish v
  | .input z i b e => relabel (focusL readPiece) (dest z i b e)
  | .send l j => relabel (focusR (focusL (sendPiece l))) (fun _ => j)
  | .ask j k => relabel (focusR (focusL askPiece)) (decideBit j k)
  | .choose j k => forkP j k
  | .scan i j k => relabel (workAt i cellRead) (decideBit j k)
  | .put i v j => relabel (workAt i (cellPut v)) (fun _ => j)
  | .left i j => relabel (workAt i westCode) (fun _ => j)
  | .right i j => relabel (workAt i eastCode) (fun _ => j)
theorem bool_dest (j k : Nat) (x : Bool) :
    decideBit j k x.toNat = if x then j else k := by cases x <;> rfl
theorem input_dest (z i b e) (s : List Letter) :
    dest z i b e (readInput 0 1 2 3 s) = readInput z i b e s := by
  match s with
  | [] | .zero::_ | .inc::_ | .node::_ => rfl
theorem input_small (s : List Letter) : readInput 0 1 2 3 s < 4 := by
  match s with
  | [] | .zero::_ | .inc::_ | .node::_ => simp [readInput]
theorem next_length (xs : List W) : (stepInput xs).length ≤ xs.length+1 := by
  match xs with
  | [] | u 0::_ | u (_+1)::_ | p _ _::_ => simp [stepInput] <;> omega
theorem work_ok {s : State n} {xs : List W} {i : Fin n} {a : Cell → Cell}
    (h : Works A c (pairCell (s.work i)) o (pairCell (a (s.work i))) t)
    (ho : o<4) (f : Nat → Nat) :
    Works A (relabel (workAt i c) f) (dataW s xs) (f o)
      (dataW (modify s i a (f o)) xs) (t+2*(i.val+1)+2+2) := by
  have h1 : Works A c (pairCell (s.work i)) o
      (pairCell ((modify s i a (f o)).work i)) t := by simpa [modify] using h
  have h2 := bank_apply h1 ho (by intro j hj; simp [modify,hj])
  exact ((h2.liftR ho _).liftR ho _).rename f

def priceStep (n L : Nat) := 30*(L+n+2)
def MatchStep (B : Lang) (s : State n) (xs : List W) (L : Nat) (c : Piece) :
    Flow (State n) → Prop
  | .stop v => c = finish v
  | .fork a b => c = forkP a.pc b.pc ∧ a = {s with pc:=a.pc} ∧ b = {s with pc:=b.pc}
  | .step r => ∃ ys, letters ys = r.inp ∧ ys.length ≤ xs.length+1 ∧
      r.query.length ≤ s.query.length+1 ∧
      Works B c (dataW s xs) r.pc (dataW r ys) (priceStep n L)
theorem oneStep (s : State n) (xs : List W) (i : Op n) (L G : Nat)
    (h : letters xs = s.inp) (h1 : xs.length ≤ L) (h2 : s.query.length ≤ L)
    (h3 : 2 * s.query.length ≤ G) :
    MatchStep (cut G A) s xs L (compile i) (tick A s i) := by
  let B := cut G A
  cases i with
  | stop v => rfl
  | choose i j => exact ⟨rfl,rfl,rfl⟩
  | input z i b e =>
    refine ⟨stepInput xs,by rw [letters_tail,h],next_length _,Nat.le_succ _,?_⟩
    have r := (read_ok B xs)
    have g : Works B readPiece (forest xs) (readInput 0 1 2 3 (letters xs))
        (forest (stepInput xs)) (14*xs.length+21) := r
    have a := (g.liftL (input_small _) (p (buffer (parse s.query)) (bank s.work))).rename (dest z i b e)
    rw [input_dest,h] at a
    exact a.more (by unfold priceStep; omega)
  | send t j =>
    refine ⟨xs,h,Nat.le_succ _,by simp,?_⟩
    have g : Works B (sendPiece t) (buffer (parse s.query)) 0
        (buffer ((parse s.query).bind (reduce t))) (14*width (parse s.query)+21) :=
      emit_ok B t (parse s.query)
    simp only [compile,dataW,parseMore]
    exact (((g.liftL (by decide) _).liftR (by decide) _).rename (fun _ => j)).more
      (by unfold priceStep; have := width_ok s.query; omega)
  | ask j k =>
    refine ⟨xs,h,Nat.le_succ _,by simp,?_⟩
    have g : Works B askPiece (buffer (parse s.query)) (replyBit B (parse s.query)).toNat
        (u 0) 7 := ask_ok B (parse s.query)
    have ho : (replyBit B (parse s.query)).toNat < 4 := by cases replyBit B _ <;> decide
    have r := ((g.liftL ho (bank s.work)).liftR ho (forest xs)).rename (decideBit j k)
    dsimp only [B] at r; rw [bool_dest,cutAnswer s.query h3] at r
    exact r.more (by unfold priceStep; omega)
  | scan i j k =>
    refine ⟨xs,h,Nat.le_succ _,Nat.le_succ _,?_⟩
    have ho : (bit (s.work i).right).toNat < 4 := by cases bit _ <;> decide
    have g := bank_apply (i:=i) (w:=s.work) (w':=s.work) (cell_read B (s.work i)) ho (fun _ _ => rfl)
    have r := ((g.liftR ho (buffer (parse s.query))).liftR ho (forest xs)).rename (decideBit j k)
    rw [bool_dest] at r
    exact r.more (by unfold priceStep; omega)
  | put i v j =>
    refine ⟨xs,h,Nat.le_succ _,Nat.le_succ _,?_⟩
    exact (work_ok (s:=s) (xs:=xs) (i:=i) (a:=fun a => a.write v) (cell_put B _ v)
      (by decide) (fun _ => j)).more (by unfold priceStep; omega)
  | left i j =>
    refine ⟨xs,h,Nat.le_succ _,Nat.le_succ _,?_⟩
    exact (work_ok (s:=s) (xs:=xs) (i:=i) (a:=Cell.west) (cell_west B _)
      (by decide) (fun _ => j)).more (by unfold priceStep; omega)
  | right i j =>
    refine ⟨xs,h,Nat.le_succ _,Nat.le_succ _,?_⟩
    exact (work_ok (s:=s) (xs:=xs) (i:=i) (a:=Cell.east) (cell_east B _)
      (by decide) (fun _ => j)).more (by unfold priceStep; omega)


def blanks : Nat → Piece
  | 0 => leave 0
  | m+1 => blanks m ;;ᵀ doOp 3 0 ;;ᵀ doOp 5 ;;ᵀ doOp 3 0 ;;ᵀ doOp 13 ;;ᵀ leave 0
def emptyBank : Nat → W
  | 0 => u 0
  | m+1 => p (p (u 0) (u 0)) (emptyBank m)
theorem blank_bank (n : Nat) : bank (n:=n) (fun _ => ⟨[],[]⟩) = emptyBank n := by
  suffices ∀ m (f : Nat → W), (∀ i < m, f i=p (u 0) (u 0)) → boxes m f=emptyBank m by
    exact this _ _ (by intro i hi; simp [slot,hi,pairCell,stack])
  intro m; induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro f hf
    rw [boxes,emptyBank,hf _ (by omega),ih _ (by intro i hi; exact hf _ (by omega))]
theorem blank_ok (A : Lang) (m : Nat) (q : W) :
    Pass A (blanks m) (u 0,q) 0 (emptyBank m,q) (5*m+1) := by
  induction m with
  | zero => exact Pass.exit _ _ _
  | succ m ih =>
    rw [blanks,show 5*(m+1)+1=5*m+1+5 by omega]
    apply ih.thenP
    apply pushR; apply downL; apply pushR; apply upL; exact Pass.exit _ _ _
def boot (n : Nat) :=
  doOp 3 0 ;;ᵀ doOp 2 ;;ᵀ blanks n ;;ᵀ doOp 3 0 ;;ᵀ
    doOp 3 0 ;;ᵀ doOp 5 ;;ᵀ doOp 6 ;;ᵀ doOp 2 ;;ᵀ doOp 13 ;;ᵀ leave 0
theorem boot_ok (A : Lang) (n : Nat) (x : W) :
    Pass A (boot n) (x,u 0) 0 (dataW (start n x) [x],u 0) (5*n+10) := by
  simp only [start,dataW,blank_bank]
  apply pushR; apply swapR
  rw [show 5*n+8=5*n+1+7 by omega]
  apply (blank_ok A n _).thenP
  apply pushR; apply pushR; apply downL; apply upR; apply swapR; apply upL
  exact Pass.exit _ _ _

-- Build a finite raw program of fixed-width blocks including one reject
-- block to cover all jumps outside the table. No oracle or clock is used.
def bound (M : Machine n) := M.foldr (fun a y => (compile a).len+y) 1
def addr (M : Machine n) (j : Nat) := (boot n).len + min j M.length * bound M
def atIndex (M : Machine n) (i : Nat) :=
  if i < (boot n).len then (boot n).emit 0 (addr M) i
  else
    let k := i-(boot n).len
    let q := k / bound M
    (compile (instr M q)).emit (addr M q) (addr M) (k%bound M)
def tabulate (f : Nat → W) : Nat → W
  | 0 => u 0
  | m+1 => p (f 0) (tabulate (fun i => f (i+1)) m)
theorem tab_get (f : Nat → W) {i m : Nat} (h : i < m) :
    fetch i (tabulate f m) = f i := by
  induction i generalizing f m with
  | zero => cases m with
    | zero => omega
    | succ _ => rfl
  | succ i ih =>
    cases m with
    | zero => omega
    | succ m => exact ih (fun j => f (j+1)) (by omega : i < m)
def image (M : Machine n) := tabulate (atIndex M) ((boot n).len+(M.length+1)*bound M)
theorem boot_pos (n : Nat) : 0 < (boot n).len := by simp [boot,seq,doOp]; omega
theorem first (M : Machine n) : Fits (image M) 0 (addr M) (boot n) := by
  intro i h
  rw [Nat.zero_add,image,tab_get _ (by omega),atIndex,if_pos h]
theorem blockWidth (M : Machine n) (q : Nat) : (compile (instr M q)).len ≤ bound M := by
  unfold instr bound
  induction M generalizing q with
  | nil => simp [compile,finish]
  | cons a M ih =>
    cases q with
    | zero => simp
    | succ i =>
      have := ih i
      simp only [List.getElem?_cons_succ,List.foldr_cons]; omega
theorem clamp (M : Machine n) (q : Nat) : instr M (min q M.length) = instr M q := by
  rcases Nat.le_total q M.length with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    simp [instr,List.getElem?_eq_none h,List.getElem?_eq_none (Nat.le_refl M.length)]
theorem linked (M : Machine n) (q : Nat) :
    Fits (image M) (addr M q) (addr M) (compile (instr M q)) := by
  intro i hi
  have h := Nat.lt_of_lt_of_le hi (blockWidth _ _)
  let a := min q M.length
  have hl := Nat.mul_le_mul_right (bound M) (show a≤M.length from Nat.min_le_right ..)
  have hb : 0 < bound M := by omega
  have e : (a * bound M+i) / bound M = a := by
    rw [Nat.add_comm,Nat.mul_comm a,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt h,Nat.zero_add]
  have f : (a * bound M+i) % bound M = i := by
    rw [Nat.add_comm,Nat.mul_comm a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have a1 : addr M q = (boot n).len + a*bound M := rfl
  rw [image,a1,tab_get _ (by rw [Nat.succ_mul]; omega),atIndex,if_neg (by omega)]
  dsimp only
  rw [show (boot n).len+a*bound M+i-(boot n).len=a*bound M+i by omega,e,f]
  have hq : addr M a = addr M q := by unfold addr; rw [min_eq_left (show a ≤ M.length from Nat.min_le_right ..)]
  rw [hq,show instr M a=instr M q from clamp M q]; rfl


theorem enterImage (M : Machine n) (x : W) (A : Lang) (d : Bool) (g : Nat) :
    run g d (image M) A x = R (image M) (cut g A) d g 0 (x,u 0) := by
  have h := first M 0 (boot_pos _)
  change l (image M) = p (u 3) (p (u 1) (u 0)) at h
  cases e : image M with
  | u i => rw [e] at h; cases h
  | p a b =>
    rw [e] at h
    change a=_ at h
    subst a
    rfl
theorem atStop {e : W} {pc : Nat} {f : Nat → Nat} {b : Bool} (hf : Fits e pc f (finish b))
    (A : Lang) (d : Bool) (g : Nat) (s : Reg) : R e A d (g+1) pc s = b := by
  have h := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at h
  unfold R; rw [raw,h]; cases b <;> rfl
theorem atFork {e : W} {pc i j : Nat} {f : Nat → Nat} (hf : Fits e pc f (forkP i j))
    (A : Lang) (d : Bool) (g : Nat) (s : Reg) :
    R e A d (g+1) pc s = (R e A d g (f i) s || (d && R e A d g (f j) s)) := by
  have h := hf 0 (Nat.le_refl 1)
  rw [Nat.add_zero] at h
  unfold R; rw [raw,h]; rfl
def simulated (M : Machine n) (A : Lang) (d : Bool) (g : Nat)
    (s : State n) (xs : List W) :=
  R (image M) A d g (addr M s.pc) (dataW s xs,u 0)
theorem simulation (M : Machine n) (A : Lang) (d : Bool) (G L t : Nat)
    (s : State n) (xs : List W) (g : Nat) (v : Bool)
    (hs : letters xs=s.inp) (hl : xs.length+t≤L)
    (hq : s.query.length+t≤L) (hc : 2*L ≤ G)
    (hg : priceStep n L*t ≤ g)
    (done : eval M A d t s = some v) :
    simulated M (cut G A) d g s xs = v := by
  induction t generalizing s xs g v with
  | zero => simp [eval] at done
  | succ t ih =>
    have p0 : 0 < priceStep n L := by unfold priceStep; omega
    rw [Nat.mul_succ] at hg
    have fit := linked M s.pc
    have ok := oneStep (A:=A) s xs (instr M s.pc) L G hs (by omega) (by omega) (by omega)
    cases g with
    | zero => omega
    | succ g =>
      rw [eval] at done
      cases e : tick A s (instr M s.pc) with
      | stop b =>
        rw [e] at done ok; simp at done
        rw [show compile (instr M s.pc) = finish b from ok] at fit
        exact (atStop fit _ _ _ _).trans done
      | step w =>
        rw [e] at done ok
        obtain ⟨ys,hy,hyl,hw,p⟩ := ok
        obtain ⟨m,hm,eq⟩ := p (u 0) _ _ _ fit d (g+1) (by omega)
        exact eq.trans (ih w ys m v hy (by omega) (by omega) (by omega) done)
      | fork a b =>
        rw [e] at done ok
        obtain ⟨eq,ea,eb⟩ := ok
        rw [eq] at fit
        have ia (r) (er : eval M A d t a = some r) :
            R (image M) (cut G A) d g (addr M a.pc) (dataW s xs,u 0) = r := by
          rw [ea] at er
          exact ih {s with pc:=a.pc} xs g r hs (by change xs.length+t≤L; omega)
            (by change s.query.length+t≤L; omega) (by omega) er
        have ib (r) (er : eval M A d t b = some r) :
            R (image M) (cut G A) d g (addr M b.pc) (dataW s xs,u 0) = r := by
          rw [eb] at er
          exact ih {s with pc:=b.pc} xs g r hs (by omega)
            (by change s.query.length+t≤L; omega) (by omega) er
        unfold simulated
        rw [atFork fit]
        cases d with
        | false => simpa only [Bool.false_and,Bool.or_false] using ia v done
        | true =>
          cases h : eval M A true t a with
          | none => simp [h] at done
          | some x =>
            cases k : eval M A true t b with
            | none => simp [h,k] at done
            | some y =>
              simp [h,k] at done
              rw [ia x h,ib y k,Bool.true_and]
              exact done


theorem compiled (M : Machine n) (A : Lang) (d : Bool) (x : W) (t G : Nat) (v : Bool)
    (h : eval M A d t (start n x) = some v)
    (hG : 5*n+10+priceStep n (t+1)*t ≤ G) (hd : 2*(t+1) ≤ G) :
    run G d (image M) A x = v := by
  rw [enterImage]
  obtain ⟨g,hg,eq⟩ := boot_ok (cut G A) n x _ _ _ (first M) d G (by omega)
  exact eq.trans (simulation M A d G (t+1) t (start n x) [x] g v (by simp [letters,start])
    (by simp [Nat.add_comm]) (by simp [start]) hd (by omega) h)

def expand (n k : Nat) := 100*(n+2)+k*2
theorem budget (n k : Nat) (x : W) :
    let t := sz x ^ k
    5*n+10+priceStep n (t+1)*t ≤ sz x ^ expand n k ∧ 2*(t+1) ≤ sz x ^ expand n k := by
  have h := two x
  let t := sz x ^ k
  have ht : 1 ≤ t := Nat.pow_pos (by omega)
  have hi : t ≤ t*t := Nat.le_mul_of_pos_right _ ht
  have hj := Nat.mul_le_mul_left n hi
  have hn : n ≤ n*t := Nat.le_mul_of_pos_right _ ht
  have hh := (low (100*(n+2))).le.trans (Nat.pow_le_pow_left h _)
  have hu := Nat.mul_le_mul_right (t*t) hh
  dsimp only
  rw [expand,Nat.pow_add,Nat.pow_mul _ k 2,Nat.pow_two]
  simp only [priceStep, Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at hu ⊢
  change 5*n+10+_ ≤ _ * (t*t) ∧ 2*t+2 ≤ _ * (t*t)
  dsimp only [t] at *
  omega
theorem compile_uniform (M : Machine n) (k : Nat) :
    ∀ A d x v, eval M A d (sz x ^ k) (start n x) = some v →
      run (sz x ^ expand n k) d (image M) A x = v := by
  intro A d x v h
  exact compiled M A d x _ _ v h (budget n k x).1 (budget n k x).2
theorem standard_in_time (A : Lang) (d : Bool) (L : Lang) :
    Standard A d L → Time poly A d L := by
  rintro ⟨n,M,k,h⟩
  exact (ptime ..).mpr ⟨image M,expand n k,fun x => compile_uniform M k A d x _ (h x)⟩
#print axioms compile_uniform
#print axioms standard_in_time
end Cofinal.Tape
