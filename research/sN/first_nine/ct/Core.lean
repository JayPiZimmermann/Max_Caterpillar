import research.sN.first_nine.Defs

/-!
# Six-row classification: shared definitions (`ct/Core.lean`)

Everything shared between the work packages of the six-row classification
(`SixRowsClassification`, `CoverCardGeFive` of `research.sN.first_nine.Defs`).
This file contains **definitions only**; see `ct/DESIGN.md`.

Conventions.

* Coordinates are `0, …, 4`; a set of coordinates is a `Nat` bitmask (`bit i` ↔ coordinate `i`).
* A *sign row* is a pair `(neg, pos)` of coordinate masks; a *profile* is a list of six sign rows.
* A *flag* is `(ord, P)`: `ord` lists the five coordinates from the highest rank to rank `0`,
  `P` is the mask of coordinates with positive sign.  It stands for the point
  `q i = ± B ^ rank i` with `B` large.
* A set of rows is a `List Bool` of length six (positional).
* All Boolean functions are written with raw recursors and the kernel-accelerated `Nat`
  operations `add, sub, mul, div, mod, pow, beq, ble` so that `kernel_rfl` is fast.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

open BigOperators

/-! ## The kernel-only reflexivity tactic -/

open Lean Elab Tactic in
/-- Close a goal `a = b` by `Eq.refl b`, leaving the definitional check to the kernel.
No axioms are introduced; if the two sides are not definitionally equal the kernel rejects
the declaration. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← g.getType
  let some (_, _, rhs) := t.eq? | throwError "kernel_rfl: goal is not an equality"
  let pf ← Meta.mkEqRefl rhs
  g.assign (← Meta.mkExpectedTypeHint pf t)

/-! ## Kernel-friendly list primitives

Functions compiled by the equation compiler (`brecOn`, matchers) cost the Lean 4.4 kernel
about 100–300 µs per recursive call, and `Nat.land`, `Nat.lor`, `Nat.shiftLeft`,
`Nat.shiftRight` are not accelerated at all (measured in `ct/smoke/Bench*.lean`).  Every
function that the kernel evaluates is therefore written with raw recursors and with the
accelerated `Nat.add/sub/mul/div/mod/pow/beq/ble` only (about 2–3 µs per recursive call).
The lemmas `l*_eq` identify the primitives with the standard `List` functions; the other
recursive functions come with their equation lemmas (all proved by `rfl`). -/

section Prims

variable {α β : Type}

def lall (p : α → Bool) (l : List α) : Bool :=
  @List.rec α (fun _ => Bool) true (fun a _ ih => p a && ih) l

def lany (p : α → Bool) (l : List α) : Bool :=
  @List.rec α (fun _ => Bool) false (fun a _ ih => p a || ih) l

def lmap (f : α → β) (l : List α) : List β :=
  @List.rec α (fun _ => List β) [] (fun a _ ih => f a :: ih) l

def lapp (l l' : List α) : List α :=
  @List.rec α (fun _ => List α) l' (fun a _ ih => a :: ih) l

def lbind (f : α → List β) (l : List α) : List β :=
  @List.rec α (fun _ => List β) [] (fun a _ ih => lapp (f a) ih) l

def lfilter (p : α → Bool) (l : List α) : List α :=
  @List.rec α (fun _ => List α) [] (fun a _ ih => cond (p a) (a :: ih) ih) l

def lsum (f : α → Nat) (l : List α) : Nat :=
  @List.rec α (fun _ => Nat) 0 (fun a _ ih => Nat.add (f a) ih) l

def llen (l : List α) : Nat :=
  @List.rec α (fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l

def lget? (l : List α) (i : Nat) : Option α :=
  @List.rec α (fun _ => Nat → Option α) (fun _ => none)
    (fun a _ ih i => @Nat.rec (fun _ => Option α) (some a) (fun i' _ => ih i') i) l i

def lgetD (l : List α) (i : Nat) (d : α) : α :=
  @List.rec α (fun _ => Nat → α) (fun _ => d)
    (fun a _ ih i => @Nat.rec (fun _ => α) a (fun i' _ => ih i') i) l i

def lset (l : List α) (i : Nat) (v : α) : List α :=
  @List.rec α (fun _ => Nat → List α) (fun _ => [])
    (fun a t ih i => @Nat.rec (fun _ => List α) (v :: t) (fun i' _ => a :: ih i') i) l i

def ldrop (l : List α) (n : Nat) : List α :=
  @List.rec α (fun _ => Nat → List α) (fun _ => [])
    (fun a t ih n => @Nat.rec (fun _ => List α) (a :: t) (fun n' _ => ih n') n) l n

def ltake (l : List α) (n : Nat) : List α :=
  @List.rec α (fun _ => Nat → List α) (fun _ => [])
    (fun a _ ih n => @Nat.rec (fun _ => List α) [] (fun n' _ => a :: ih n') n) l n

def lfoldl (f : β → α → β) (l : List α) (s : β) : β :=
  @List.rec α (fun _ => β → β) (fun s => s) (fun a _ ih s => ih (f s a)) l s

def lzipOr (A B : List Bool) : List Bool :=
  @List.rec Bool (fun _ => List Bool → List Bool) (fun _ => [])
    (fun a _ ih B => @List.rec Bool (fun _ => List Bool) [] (fun b B' _ => (a || b) :: ih B') B) A B

theorem lall_eq (p : α → Bool) (l : List α) : lall p l = l.all p := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.all_cons, ← ih]; rfl

theorem lany_eq (p : α → Bool) (l : List α) : lany p l = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.any_cons, ← ih]; rfl

theorem lmap_eq (f : α → β) (l : List α) : lmap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ← ih]; rfl

theorem lapp_eq (l l' : List α) : lapp l l' = l ++ l' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, ← ih]; rfl

theorem lbind_eq (f : α → List β) (l : List α) : lbind f l = l.bind f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_bind, ← ih, ← lapp_eq]; rfl

theorem lfilter_eq (p : α → Bool) (l : List α) : lfilter p l = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show cond (p a) (a :: lfilter p l) (lfilter p l) = _
    rw [ih]; cases h : p a <;> simp [List.filter, h]

theorem lsum_eq (f : α → Nat) (l : List α) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

theorem llen_eq (l : List α) : llen l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, ← ih]; rfl

theorem lget?_eq (l : List α) (i : Nat) : lget? l i = l.get? i := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => rw [List.get?_cons_succ, ← ih]; rfl

theorem lgetD_eq (l : List α) (i : Nat) (d : α) : lgetD l i d = l.getD i d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ, ← ih]; rfl

theorem lset_eq (l : List α) (i : Nat) (v : α) : lset l i v = l.set i v := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => rw [List.set_succ, ← ih]; rfl

theorem ldrop_eq (l : List α) (n : Nat) : ldrop l n = l.drop n := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a l ih => cases n with
    | zero => rfl
    | succ n => rw [List.drop_succ_cons, ← ih]; rfl

theorem ltake_eq (l : List α) (n : Nat) : ltake l n = l.take n := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a l ih => cases n with
    | zero => rfl
    | succ n => rw [List.take_cons_succ, ← ih]; rfl

theorem lfoldl_eq (f : β → α → β) (l : List α) (s : β) : lfoldl f l s = l.foldl f s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ← ih]; rfl

theorem lzipOr_eq (A B : List Bool) : lzipOr A B = List.zipWith or A B := by
  induction A generalizing B with
  | nil => cases B <;> rfl
  | cons a A ih => cases B with
    | nil => rfl
    | cons b B => rw [List.zipWith_cons_cons, ← ih]; rfl

end Prims

/-! ## Bit masks -/

/-- Bit `i` of `m`. -/
def tb (m i : Nat) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 i)) 2) 1

theorem tb_eq (m i : Nat) : tb m i = Nat.beq (m / 2 ^ i % 2) 1 := rfl

/-- `Nat` inequality as a `Bool`. -/
def nne (a b : Nat) : Bool := !Nat.beq a b

/-- Equality of Booleans. -/
def bsame (a b : Bool) : Bool := cond a b (!b)

/-- `f` holds at all five coordinates. -/
def all5 (f : Nat → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4

/-- `f` holds at one of the five coordinates. -/
def any5 (f : Nat → Bool) : Bool := f 0 || f 1 || f 2 || f 3 || f 4

/-- A sign row: `(neg, pos)`, the masks of the negative and the positive coordinates. -/
abbrev SRow := Nat × Nat

/-- Coordinate `i` is in the support of the sign row. -/
def sup (r : SRow) (i : Nat) : Bool := tb r.1 i || tb r.2 i

/-! ## Flags -/

/-- `ord` is a list of the five coordinates `0, …, 4` without repetition. -/
def ordOK (ord : List Nat) : Bool :=
  Nat.beq (llen ord) 5 && all5 (fun i => lany (Nat.beq i) ord)

/-- The first coordinate of `ord` satisfying `S` (`5` if there is none). -/
def leader (S : Nat → Bool) (ord : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) 5 (fun i _ ih => cond (S i) i ih) ord

theorem leader_nil (S : Nat → Bool) : leader S [] = 5 := rfl
theorem leader_cons (S : Nat → Bool) (i : Nat) (ord : List Nat) :
    leader S (i :: ord) = cond (S i) i (leader S ord) := rfl

/-- Is the row positive at the flag point `(ord, P)`?  The sign of the row is the sign of its
leading coefficient times the sign of the leading coordinate. -/
def rowActive (ord : List Nat) (P : Nat) (r : SRow) : Bool :=
  cond (tb P (leader (sup r) ord)) (tb r.2 (leader (sup r) ord)) (tb r.1 (leader (sup r) ord))

/-- The set of active rows at a flag. -/
def activeList (ord : List Nat) (P : Nat) (M : List SRow) : List Bool :=
  lmap (rowActive ord P) M

/-- The maximal coordinate at the flag point: the first positive coordinate of `ord`, and the
last coordinate of `ord` if there is no positive one. -/
def winner (P : Nat) (ord : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) 5
    (fun i rest ih => @List.rec Nat (fun _ => Nat) i (fun _ _ _ => cond (tb P i) i ih) rest) ord

theorem winner_nil (P : Nat) : winner P [] = 5 := rfl
theorem winner_single (P i : Nat) : winner P [i] = i := rfl
theorem winner_cons (P i j : Nat) (ord : List Nat) :
    winner P (i :: j :: ord) = cond (tb P i) i (winner P (j :: ord)) := rfl

/-! ## Cuts (a cut is a mask; only its bits `0, …, 4` matter) -/

/-- The row does not cross the cut `C`: its support is inside `C` or disjoint from `C`. -/
def noCross (C : Nat) (r : SRow) : Bool :=
  all5 (fun i => !(sup r i) || tb C i) || all5 (fun i => !(sup r i && tb C i))

/-- All entries of the row inside `C` have the same strict sign and there is one.  For a real
row with this sign row the sum over `C` is nonzero. -/
def oneSigned (C : Nat) (r : SRow) : Bool :=
  (all5 (fun i => !(tb r.1 i && tb C i)) && any5 (fun i => tb r.2 i && tb C i)) ||
    (all5 (fun i => !(tb r.2 i && tb C i)) && any5 (fun i => tb r.1 i && tb C i))

/-- Every row of the set `A` satisfies `p` (positional; stops at the shorter list). -/
def allRows (p : SRow → Bool) (A : List Bool) (M : List SRow) : Bool :=
  @List.rec Bool (fun _ => List SRow → Bool) (fun _ => true)
    (fun b _ ih M => @List.rec SRow (fun _ => Bool) true (fun r M' _ => (!b || p r) && ih M') M)
    A M

theorem allRows_nil (p : SRow → Bool) (M : List SRow) : allRows p [] M = true := rfl
theorem allRows_cons_nil (p : SRow → Bool) (b : Bool) (A : List Bool) :
    allRows p (b :: A) [] = true := rfl
theorem allRows_cons (p : SRow → Bool) (b : Bool) (A : List Bool) (r : SRow) (M : List SRow) :
    allRows p (b :: A) (r :: M) = ((!b || p r) && allRows p A M) := rfl

/-! ## The proof checker

A state is a list of established facts about the unknown linear form `ell` and the rows:

* a *cell* `(A, a)`: every `v` orthogonal to the rows of `A` has `ell · v = v a`;
* a *pair* `(A, a, b)`: every `v` orthogonal to the rows of `A` has `v a = v b`;
* an *equation* `(C, rhs)`: `∑ i in C, ell i = rhs`;
* `contra`: a contradiction has been derived.

New facts are appended at the end, so the index of a fact never changes.
-/

structure State where
  cells : List (List Bool × Nat)
  pairs : List (List Bool × Nat × Nat)
  eqs : List (Nat × Nat)
  contra : Bool

def State.init : State := ⟨[], [], [], false⟩

/-- One proof step. -/
inductive Step where
  /-- New cell from the flag `(ord, P)`. -/
  | flag (ord : List Nat) (P : Nat)
  /-- Cell `c = (A, a)`, cut `C` crossed by no row of `A`: new equation `(C, [a ∈ C])`. -/
  | cellEq (c C : Nat)
  /-- Cell `c = (A, a)`, row `j`, equation `e = (C, [a ∈ C])`: if row `j` is one-signed on `C`
  and no other row of `A` crosses `C`: new cell `(A \ {j}, a)`. -/
  | cellPeel (c j e : Nat)
  /-- Cells `c = (A, a)`, `d = (B, b)`: new pair `(A ∪ B, a, b)`. -/
  | pair (c d : Nat)
  /-- Pair `p = (A, a, b)`, row `j`, cut `C` not separating `a, b`: if row `j` is one-signed
  on `C` and no other row of `A` crosses `C`: new pair `(A \ {j}, a, b)`. -/
  | pairPeel (p j C : Nat)
  /-- Pair `p = (A, a, b)`, cut `C` separating `a, b` crossed by no row of `A`: contradiction. -/
  | pairCut (p C : Nat)
  /-- `m * (C, rhs) + ∑ R = ∑ L` (as formal equations, `m ≠ 0`): new equation `(C, rhs)`;
  contradiction if `C = 0` and `rhs ≠ 0`. -/
  | derive (C m rhs : Nat) (L R : List Nat)

/-- `0` or `1`. -/
def b2n (b : Bool) : Nat := cond b 1 0

/-- Number of the equations with index in `L` whose cut contains `i` (with multiplicity). -/
def cnt (eqs : List (Nat × Nat)) (i : Nat) (L : List Nat) : Nat :=
  lsum (fun e => b2n (tb (lgetD eqs e (0, 0)).1 i)) L

/-- Sum of the right-hand sides of the equations with index in `L`. -/
def rsum (eqs : List (Nat × Nat)) (L : List Nat) : Nat :=
  lsum (fun e => (lgetD eqs e (0, 0)).2) L

/-- The linear-combination test of `Step.derive`. -/
def deriveOK (eqs : List (Nat × Nat)) (C m rhs : Nat) (L R : List Nat) : Bool :=
  nne m 0 &&
    all5 (fun i => Nat.beq (Nat.add (Nat.mul m (b2n (tb C i))) (cnt eqs i R)) (cnt eqs i L)) &&
    Nat.beq (Nat.add (Nat.mul m rhs) (rsum eqs R)) (rsum eqs L)

/-- Execute one step.  A step whose side conditions fail leaves the state unchanged. -/
def step (M : List SRow) (s : State) : Step → State
  | .flag ord P =>
      cond (ordOK ord) { s with cells := lapp s.cells [(activeList ord P M, winner P ord)] } s
  | .cellEq c C =>
      match lget? s.cells c with
      | none => s
      | some (A, a) =>
          cond (allRows (noCross C) A M) { s with eqs := lapp s.eqs [(C, b2n (tb C a))] } s
  | .cellPeel c j e =>
      match lget? s.cells c, lget? M j, lget? s.eqs e with
      | some (A, a), some r, some (C, rhs) =>
          cond (Nat.beq rhs (b2n (tb C a)) && oneSigned C r &&
              allRows (noCross C) (lset A j false) M)
            { s with cells := lapp s.cells [(lset A j false, a)] } s
      | _, _, _ => s
  | .pair c d =>
      match lget? s.cells c, lget? s.cells d with
      | some (A, a), some (B, b) => { s with pairs := lapp s.pairs [(lzipOr A B, a, b)] }
      | _, _ => s
  | .pairPeel p j C =>
      match lget? s.pairs p, lget? M j with
      | some (A, a, b), some r =>
          cond (bsame (tb C a) (tb C b) && oneSigned C r &&
              allRows (noCross C) (lset A j false) M)
            { s with pairs := lapp s.pairs [(lset A j false, a, b)] } s
      | _, _ => s
  | .pairCut p C =>
      match lget? s.pairs p with
      | none => s
      | some (A, a, b) =>
          cond (!bsame (tb C a) (tb C b) && allRows (noCross C) A M) { s with contra := true } s
  | .derive C m rhs L R =>
      cond (deriveOK s.eqs C m rhs L R)
        { s with eqs := lapp s.eqs [(C, rhs)], contra := s.contra || (Nat.beq C 0 && nne rhs 0) }
        s

/-- Execute a list of steps. -/
def runSteps (M : List SRow) (steps : List Step) (s : State) : State :=
  lfoldl (step M) steps s

/-- Equality test for equations. -/
def eqBeq (p q : Nat × Nat) : Bool := Nat.beq p.1 q.1 && Nat.beq p.2 q.2

/-- The equations `ell 0 = 1`, `ell i = 0` for `i ≠ 0`. -/
def e0Eqs : List (Nat × Nat) := [(1, 1), (2, 0), (4, 0), (8, 0), (16, 0)]

/-- Equality test for profiles. -/
def profBeq (M M' : List SRow) : Bool :=
  @List.rec SRow (fun _ => List SRow → Bool)
    (fun M' => @List.rec SRow (fun _ => Bool) true (fun _ _ _ => false) M')
    (fun r _ ih M' => @List.rec SRow (fun _ => Bool) false
      (fun r' M'' _ => Nat.beq r.1 r'.1 && Nat.beq r.2 r'.2 && ih M'') M')
    M M'

theorem profBeq_nil_nil : profBeq [] [] = true := rfl
theorem profBeq_nil_cons (r : SRow) (M : List SRow) : profBeq [] (r :: M) = false := rfl
theorem profBeq_cons_nil (r : SRow) (M : List SRow) : profBeq (r :: M) [] = false := rfl
theorem profBeq_cons_cons (r r' : SRow) (M M' : List SRow) :
    profBeq (r :: M) (r' :: M') = (Nat.beq r.1 r'.1 && Nat.beq r.2 r'.2 && profBeq M M') := rfl

/-- The four bowtie profiles, on the support family `[3, 5, 6, 9, 17, 24]`
(`{0,1}, {0,2}, {1,2}, {0,3}, {0,4}, {3,4}`): the rows `{0,k}` are negative at `0`. -/
def bowtieProfiles : List (List SRow) :=
  [[(1, 2), (1, 4), (2, 4), (1, 8), (1, 16), (8, 16)],
   [(1, 2), (1, 4), (2, 4), (1, 8), (1, 16), (16, 8)],
   [(1, 2), (1, 4), (4, 2), (1, 8), (1, 16), (8, 16)],
   [(1, 2), (1, 4), (4, 2), (1, 8), (1, 16), (16, 8)]]

/-- The per-profile check: the steps derive a contradiction, or the profile is a bowtie
profile and the steps derive `ell = e_0`. -/
def checkProfile (M : List SRow) (steps : List Step) : Bool :=
  (runSteps M steps State.init).contra ||
    (lany (profBeq M) bowtieProfiles &&
      lall (fun q => lany (eqBeq q) (runSteps M steps State.init).eqs) e0Eqs)

/-! ## Sign profiles of a support family -/

/-- The numbers `1, …, 30`: the proper nonempty coordinate masks. -/
def nums30 : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30]

/-- The sign rows with support exactly `S` having both signs (only `(0, 0)` for `S = 0`),
in increasing order of the negative mask. -/
def rowChoices (S : Nat) : List SRow :=
  cond (Nat.beq S 0) [(0, 0)]
    (lmap (fun n => (n, Nat.sub S n))
      (lfilter (fun n => nne n S && all5 (fun i => !(tb n i) || tb S i)) nums30))

/-- All sign profiles of a list of supports; the first row varies slowest. -/
def profilesOf (F : List Nat) : List (List SRow) :=
  @List.rec Nat (fun _ => List (List SRow)) [[]]
    (fun S _ ih => lbind (fun r => lmap (fun M => r :: M) ih) (rowChoices S)) F

theorem profilesOf_nil : profilesOf [] = [[]] := rfl
theorem profilesOf_cons (S : Nat) (F : List Nat) :
    profilesOf (S :: F) = lbind (fun r => lmap (fun M => r :: M) (profilesOf F)) (rowChoices S) :=
  rfl

/-! ## Support patterns -/

/-- The 26 coordinate sets with at least two elements. -/
def allMasks : List Nat :=
  [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
    30, 31]

/-- A possible support of a zero-sum row: empty or with at least two elements. -/
def validMaskB (m : Nat) : Bool := Nat.beq m 0 || lany (Nat.beq m) allMasks

/-- The thirty covering requirements `(I, A)`; a support `m` satisfies `(I, A)` if `m ⊆ I`
and `m ∩ A ≠ ∅`.  C3 for a triple `T` is `(T, T)`; C4 for `(I, a)` is `(I, {a})`. -/
def reqs : List (Nat × Nat) :=
  [(7, 7), (11, 11), (13, 13), (14, 14), (19, 19), (21, 21), (22, 22), (25, 25), (26, 26),
    (28, 28),
    (15, 1), (15, 2), (15, 4), (15, 8), (23, 1), (23, 2), (23, 4), (23, 16),
    (27, 1), (27, 2), (27, 8), (27, 16), (29, 1), (29, 4), (29, 8), (29, 16),
    (30, 2), (30, 4), (30, 8), (30, 16)]

/-- The support `m` satisfies the requirement `q` (only the bits `0, …, 4` matter). -/
def sat (q : Nat × Nat) (m : Nat) : Bool :=
  all5 (fun i => !(tb m i) || tb q.1 i) && any5 (fun i => tb m i && tb q.2 i)

/-- C3 and C4 for a list of supports. -/
def coverB (l : List Nat) : Bool := lall (fun q => lany (sat q) l) reqs

/-- The image of the coordinate set `m` under `i ↦ σ[i]` (for injective `σ`). -/
def permMask (σ : List Nat) (m : Nat) : Nat :=
  @List.rec Nat (fun _ => Nat → Nat) (fun _ => 0)
    (fun s _ ih m => Nat.add (cond (Nat.beq (Nat.mod m 2) 1) (Nat.pow 2 s) 0) (ih (Nat.div m 2)))
    σ m

theorem permMask_nil (m : Nat) : permMask [] m = 0 := rfl
theorem permMask_cons (s : Nat) (σ : List Nat) (m : Nat) :
    permMask (s :: σ) m = cond (Nat.beq (m % 2) 1) (2 ^ s) 0 + permMask σ (m / 2) := rfl

/-- Insertion into a sorted list. -/
def ins (a : Nat) (l : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [a] (fun b l ih => cond (Nat.ble a b) (a :: b :: l) (b :: ih)) l

theorem ins_nil (a : Nat) : ins a [] = [a] := rfl
theorem ins_cons (a b : Nat) (l : List Nat) :
    ins a (b :: l) = cond (Nat.ble a b) (a :: b :: l) (b :: ins a l) := rfl

/-- Insertion sort. -/
def isort (l : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [] (fun a _ ih => ins a ih) l

theorem isort_nil : isort [] = [] := rfl
theorem isort_cons (a : Nat) (l : List Nat) : isort (a :: l) = ins a (isort l) := rfl

/-- The 46 canonical support families: sorted lists of six supports.  Entries 0–2 are the
five-row families padded with an empty support; entry 8 is the bowtie family. -/
def families : List (List Nat) :=
  [[0, 3, 5, 10, 20, 24], [0, 3, 5, 10, 20, 25], [0, 3, 5, 14, 22, 24],
   [3, 3, 5, 10, 20, 24], [3, 3, 5, 10, 20, 25], [3, 3, 5, 12, 22, 24],
   [3, 3, 5, 14, 22, 24], [3, 3, 12, 20, 25, 26], [3, 5, 6, 9, 17, 24],
   [3, 5, 6, 9, 18, 24], [3, 5, 6, 9, 18, 28], [3, 5, 6, 9, 19, 24],
   [3, 5, 6, 9, 22, 24], [3, 5, 6, 9, 23, 24], [3, 5, 6, 11, 19, 24],
   [3, 5, 6, 11, 21, 24], [3, 5, 6, 11, 23, 24], [3, 5, 6, 15, 23, 24],
   [3, 5, 7, 10, 20, 24], [3, 5, 7, 10, 20, 25], [3, 5, 7, 10, 22, 24],
   [3, 5, 7, 14, 22, 24], [3, 5, 9, 14, 18, 20], [3, 5, 9, 14, 18, 28],
   [3, 5, 10, 12, 22, 25], [3, 5, 10, 13, 20, 24], [3, 5, 10, 13, 20, 25],
   [3, 5, 10, 13, 22, 24], [3, 5, 10, 15, 20, 24], [3, 5, 10, 15, 20, 25],
   [3, 5, 10, 20, 24, 31], [3, 5, 10, 20, 25, 25], [3, 5, 10, 20, 25, 26],
   [3, 5, 10, 20, 25, 27], [3, 5, 10, 20, 25, 30], [3, 5, 10, 20, 25, 31],
   [3, 5, 10, 22, 25, 28], [3, 5, 11, 14, 22, 24], [3, 5, 14, 14, 22, 24],
   [3, 5, 14, 15, 22, 24], [3, 5, 14, 22, 24, 25], [3, 5, 14, 22, 24, 26],
   [3, 5, 14, 22, 24, 27], [3, 5, 14, 22, 24, 30], [3, 5, 14, 22, 24, 31],
   [3, 12, 21, 22, 25, 26]]

/-! ## Compact certificates

Step lists are stored as one natural number each (base-256 digits, lowest first), because
elaborating literals of type `List (List Step)` is slow.  The decoder is not part of any
soundness argument: `checkAllEnc` only ever feeds `decode 1000 n` to `checkProfile`.
(Do not pack a whole chunk into one numeral: slicing huge numerals in the kernel is slow and
memory-hungry; do not use list literals with more than a few hundred entries either.)

Digit stream: a sequence of steps, each an opcode followed by its arguments, ended by `0`.
`1 o₀ o₁ o₂ o₃ o₄ P` flag; `2 c C` cellEq; `3 c j e` cellPeel; `4 c d` pair; `5 p j C` pairPeel;
`6 p C` pairCut; `7 C m rhs |L| L… |R| R…` derive. -/

/-- The lowest `k` base-256 digits of `n`. -/
def digs (k n : Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih n => Nat.mod n 256 :: ih (Nat.div n 256)) k n

/-- Digit `k` of `n` in base 256. -/
def dg (n k : Nat) : Nat := Nat.mod (Nat.div n (Nat.pow 256 k)) 256

/-- Decode one step from the digits above the opcode `op`; returns the step and the rest. -/
def decode1 (op n : Nat) : Option (Step × Nat) :=
  cond (Nat.beq op 1) (some (Step.flag (digs 5 n) (dg n 5), Nat.div n (Nat.pow 256 6))) <|
  cond (Nat.beq op 2) (some (Step.cellEq (dg n 0) (dg n 1), Nat.div n (Nat.pow 256 2))) <|
  cond (Nat.beq op 3) (some (Step.cellPeel (dg n 0) (dg n 1) (dg n 2), Nat.div n (Nat.pow 256 3))) <|
  cond (Nat.beq op 4) (some (Step.pair (dg n 0) (dg n 1), Nat.div n (Nat.pow 256 2))) <|
  cond (Nat.beq op 5) (some (Step.pairPeel (dg n 0) (dg n 1) (dg n 2), Nat.div n (Nat.pow 256 3))) <|
  cond (Nat.beq op 6) (some (Step.pairCut (dg n 0) (dg n 1), Nat.div n (Nat.pow 256 2))) <|
  cond (Nat.beq op 7)
    (some (Step.derive (dg n 0) (dg n 1) (dg n 2) (digs (dg n 3) (Nat.div n (Nat.pow 256 4)))
        (digs (dg n (Nat.add 4 (dg n 3))) (Nat.div n (Nat.pow 256 (Nat.add 5 (dg n 3))))),
      Nat.div n (Nat.pow 256 (Nat.add (Nat.add 5 (dg n 3)) (dg n (Nat.add 4 (dg n 3)))))))
    none

/-- Decode a step list (`fuel` bounds the number of steps). -/
def decode (fuel n : Nat) : List Step :=
  @Nat.rec (fun _ => Nat → List Step) (fun _ => [])
    (fun _ ih n =>
      @Option.rec (Step × Nat) (fun _ => List Step) [] (fun x => x.1 :: ih x.2)
        (decode1 (Nat.mod n 256) (Nat.div n 256)))
    fuel n

/-- Positional check of a list of profiles against a list of encoded certificates. -/
def checkAllEnc (Ms : List (List SRow)) (cs : List Nat) : Bool :=
  @List.rec (List SRow) (fun _ => List Nat → Bool) (fun _ => true)
    (fun M _ ih cs => @List.rec Nat (fun _ => Bool) false
      (fun c cs' _ => checkProfile M (decode 1000 c) && ih cs') cs)
    Ms cs

theorem checkAllEnc_nil (cs : List Nat) : checkAllEnc [] cs = true := rfl
theorem checkAllEnc_cons_nil (M : List SRow) (Ms : List (List SRow)) :
    checkAllEnc (M :: Ms) [] = false := rfl
theorem checkAllEnc_cons (M : List SRow) (Ms : List (List SRow)) (c : Nat) (cs : List Nat) :
    checkAllEnc (M :: Ms) (c :: cs) = (checkProfile M (decode 1000 c) && checkAllEnc Ms cs) := rfl

/-- The chunk `[lo, lo + len)` of the profiles of family number `f`. -/
def chunkOf (f lo len : Nat) : List (List SRow) :=
  ltake (ldrop (profilesOf (lgetD families f [])) lo) len

/-! ## Real rows -/

/-- Value of a point at a coordinate given as a natural number (`0` out of range). -/
noncomputable def pt (v : Point 5) (i : Nat) : ℝ := if h : i < 5 then v ⟨i, h⟩ else 0

/-- The sum of the entries of `a` over the coordinate set `C`. -/
noncomputable def maskSum (C : Nat) (a : Point 5) : ℝ := ∑ i : Fin 5, if tb C i = true then a i else 0

open Classical in
/-- The mask of the coordinates where `p` holds. -/
noncomputable def maskOf (p : Fin 5 → Prop) : Nat := ∑ i : Fin 5, if p i then 2 ^ (i : Nat) else 0

/-- The masks of the negative, positive, nonzero coordinates of a real row. -/
noncomputable def negMask (a : Point 5) : Nat := maskOf fun i => a i < 0
noncomputable def posMask (a : Point 5) : Nat := maskOf fun i => 0 < a i
noncomputable def suppMask (a : Point 5) : Nat := maskOf fun i => a i ≠ 0

/-- The sign profile of six real rows. -/
noncomputable def sigOf (R : Fin 6 → Point 5) : List SRow :=
  List.ofFn fun k => (negMask (R k), posMask (R k))

/-- The support pattern of six real rows. -/
noncomputable def suppList (R : Fin 6 → Point 5) : List Nat := List.ofFn fun k => suppMask (R k)

/-! ## The statements exchanged between the work packages -/

/-- **Flag cells** (analysis).  At the flag `(ord, P)`, every direction orthogonal to the
active rows has `ell`-slope equal to its slope at the winning coordinate. -/
def FlagCell : Prop :=
  ∀ (R : Fin 6 → Point 5) (ell : Point 5), Factors R ell →
    ∀ (ord : List Nat) (P : Nat), ordOK ord = true →
      ∀ v : Point 5,
        (∀ k : Fin 6, (activeList ord P (sigOf R)).getD (k : Nat) false = true →
            lin (R k) v = 0) →
          lin ell v = pt v (winner P ord)

/-- **Soundness of the checker.**  For real zero-sum rows through which `max₅ - ell` factors,
no step list derives a contradiction and every derived equation holds for `ell`. -/
def CheckerSound : Prop :=
  ∀ (R : Fin 6 → Point 5) (ell : Point 5), (∀ k, ∑ i, R k i = 0) → Factors R ell →
    ∀ steps : List Step,
      (runSteps (sigOf R) steps State.init).contra = false ∧
        ∀ q ∈ (runSteps (sigOf R) steps State.init).eqs, maskSum q.1 ell = (q.2 : ℝ)

/-- **Classification of the support patterns.**  Every list of six admissible supports
satisfying C3 and C4 is carried by a coordinate permutation to a canonical family, up to
the order of the rows. -/
def SupportClassification : Prop :=
  ∀ l : List Nat, l.length = 6 → (∀ m ∈ l, validMaskB m = true) → coverB l = true →
    ∃ σ : List Nat, ordOK σ = true ∧ isort (l.map (permMask σ)) ∈ families

/-- **The finite certificate.**  Every sign profile of every canonical family passes the
checker with some step list. -/
def ProfilesChecked : Prop :=
  ∀ F ∈ families, ∀ M ∈ profilesOf F, ∃ steps : List Step, checkProfile M steps = true

/-- **Reduction to a canonical family.** -/
def Reduction : Prop :=
  ∀ (ι : Type) [Fintype ι] (r : ι → Point 5) (ell : Point 5),
    Fintype.card ι ≤ 6 → (∀ j, ∑ i, r j i = 0) → CoverThree r → CoverFour r → Factors r ell →
      ∃ (R : Fin 6 → Point 5) (ell' : Point 5),
        (∀ k, ∑ i, R k i = 0) ∧ Factors R ell' ∧ suppList R ∈ families ∧
          (IsBowtie R ell' → IsBowtie r ell)

/-- **Classification on a canonical family.** -/
def Canonical : Prop :=
  ∀ (R : Fin 6 → Point 5) (ell : Point 5),
    (∀ k, ∑ i, R k i = 0) → Factors R ell → suppList R ∈ families → IsBowtie R ell

end MaxCaterpillar.Frontier.FirstNine.CT
