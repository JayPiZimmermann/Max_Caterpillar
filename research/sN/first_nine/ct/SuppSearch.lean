import research.sN.first_nine.ct.Core

/-!
# Support classification: the search and its certificate format (`ct/SuppSearch.lean`)

Definitions only (plus equation lemmas proved by `rfl`).  `leaves 6 []` lists, up to the
order of the rows, every list of six admissible supports satisfying C3 and C4 (soundness:
work package S).  `checkLeaves` checks, with one certificate number per leaf, that each leaf
is carried to a canonical family by a coordinate permutation.
-/

set_option autoImplicit false

noncomputable section

namespace MaxCaterpillar.Frontier.FirstNine.CT

/-- The first requirement of the list satisfied by no chosen support. -/
def firstUnsat (chosen : List Nat) (qs : List (Nat × Nat)) : Option (Nat × Nat) :=
  @List.rec (Nat × Nat) (fun _ => Option (Nat × Nat)) none
    (fun q _ ih => cond (lany (sat q) chosen) ih (some q)) qs

theorem firstUnsat_nil (chosen : List Nat) : firstUnsat chosen [] = none := rfl
theorem firstUnsat_cons (chosen : List Nat) (q : Nat × Nat) (qs : List (Nat × Nat)) :
    firstUnsat chosen (q :: qs) = cond (lany (sat q) chosen) (firstUnsat chosen qs) (some q) := rfl

/-- All lists `ms.reverse ++ chosen` with `ms` a list of `n` admissible supports. -/
def completions (n : Nat) (chosen : List Nat) : List (List Nat) :=
  @Nat.rec (fun _ => List Nat → List (List Nat)) (fun chosen => [chosen])
    (fun _ ih chosen => lbind (fun m => ih (m :: chosen)) (0 :: allMasks)) n chosen

theorem completions_zero (chosen : List Nat) : completions 0 chosen = [chosen] := rfl
theorem completions_succ (n : Nat) (chosen : List Nat) :
    completions (n + 1) chosen = lbind (fun m => completions n (m :: chosen)) (0 :: allMasks) := rfl

/-- One level of the search, given the search `rec` for one row less. -/
def leavesStep (n : Nat) (rec : List Nat → List (List Nat)) (chosen : List Nat) :
    List (List Nat) :=
  @Option.rec (Nat × Nat) (fun _ => List (List Nat)) (completions (n + 1) chosen)
    (fun q => lbind (fun m => rec (m :: chosen)) (lfilter (sat q) allMasks))
    (firstUnsat chosen reqs)

/-- The leaves of the search with `n` rows still to choose: branch on the first unsatisfied
requirement; when all requirements are satisfied, complete arbitrarily. -/
def leaves (n : Nat) (chosen : List Nat) : List (List Nat) :=
  @Nat.rec (fun _ => List Nat → List (List Nat))
    (fun chosen => @Option.rec (Nat × Nat) (fun _ => List (List Nat)) [chosen] (fun _ => [])
      (firstUnsat chosen reqs))
    (fun n ih chosen => leavesStep n ih chosen) n chosen

theorem leaves_zero (chosen : List Nat) :
    leaves 0 chosen = @Option.rec (Nat × Nat) (fun _ => List (List Nat)) [chosen] (fun _ => [])
      (firstUnsat chosen reqs) := rfl
theorem leaves_succ (n : Nat) (chosen : List Nat) :
    leaves (n + 1) chosen =
      @Option.rec (Nat × Nat) (fun _ => List (List Nat)) (completions (n + 1) chosen)
        (fun q => lbind (fun m => leaves n (m :: chosen)) (lfilter (sat q) allMasks))
        (firstUnsat chosen reqs) := rfl

/-- Equality test for lists of natural numbers. -/
def listBeq (l l' : List Nat) : Bool :=
  @List.rec Nat (fun _ => List Nat → Bool)
    (fun l' => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false) l')
    (fun a _ ih l' => @List.rec Nat (fun _ => Bool) false (fun b l'' _ => Nat.beq a b && ih l'') l')
    l l'

theorem listBeq_nil_nil : listBeq [] [] = true := rfl
theorem listBeq_nil_cons (b : Nat) (l : List Nat) : listBeq [] (b :: l) = false := rfl
theorem listBeq_cons_nil (a : Nat) (l : List Nat) : listBeq (a :: l) [] = false := rfl
theorem listBeq_cons_cons (a b : Nat) (l l' : List Nat) :
    listBeq (a :: l) (b :: l') = (Nat.beq a b && listBeq l l') := rfl

/-- The coordinate permutation stored in a certificate number (base-8 digits 0–4). -/
def sigmaOf (c : Nat) : List Nat :=
  [Nat.mod c 8, Nat.mod (Nat.div c 8) 8, Nat.mod (Nat.div c 64) 8, Nat.mod (Nat.div c 512) 8,
    Nat.mod (Nat.div c 4096) 8]

/-- The certificate number `c` carries the leaf to the family number `c / 32768`. -/
def leafOK (leaf : List Nat) (c : Nat) : Bool :=
  @Option.rec (List Nat) (fun _ => Bool) false
    (fun F => ordOK (sigmaOf c) && listBeq (isort (lmap (permMask (sigmaOf c)) leaf)) F)
    (lget? families (Nat.div c 32768))

/-- Positional check of the leaves against the certificate numbers. -/
def checkLeaves (ls : List (List Nat)) (cs : List Nat) : Bool :=
  @List.rec (List Nat) (fun _ => List Nat → Bool) (fun _ => true)
    (fun l _ ih cs => @List.rec Nat (fun _ => Bool) false (fun c cs' _ => leafOK l c && ih cs') cs)
    ls cs

theorem checkLeaves_nil (cs : List Nat) : checkLeaves [] cs = true := rfl
theorem checkLeaves_cons_nil (l : List Nat) (ls : List (List Nat)) :
    checkLeaves (l :: ls) [] = false := rfl
theorem checkLeaves_cons (l : List Nat) (ls : List (List Nat)) (c : Nat) (cs : List Nat) :
    checkLeaves (l :: ls) (c :: cs) = (leafOK l c && checkLeaves ls cs) := rfl

end MaxCaterpillar.Frontier.FirstNine.CT
