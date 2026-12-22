import Formalization69BohnIcalp25Automa.Model.Prelude
import Formalization69BohnIcalp25Automa.Model.Operations
import Formalization69BohnIcalp25Automa.Meta.CostSeal
import Formalization69BohnIcalp25Automa.Meta.ModelClosure

/-!
# The appendix procedure with explicit corrections

All implementations below are concrete. Their semantic and time certificates
remain proof obligations.

* Preliminaries 21, 52–55 and appendix/saturation.tex 8, 24–26, 88, 103,
  155–157 → `explore`, `preparedStart`, `preparedStep`. Given ordered letters,
  a start, a charged step and a vertex bound N, the FIFO returns discovered
  (vertex, word) entries and an optional first failure. Prove distinct discovery,
  shortest shortlex labels, prefix closure for ordinary access, and coverage
  after N removals or an empty queue. The visited list is in reverse discovery
  order. Each expansion scans s letters, compares up to N keys per successor,
  and copies a path and a queue spine of length at most N. Ordinary access
  includes ε. Positive access starts with edges so even a return to the start
  has a positive name of length at most N. The lazy product from q must run to
  (D_q(x), T_q(x)), preserving finality with K_q = n k_q and no table rebuild.
* Appendix 12–16, 33–35, 80–104, 172–177 → `eligible`, `shiftAt`, `shiftTest`.
  For each reachable (q,u) and a, the product of two prepared runs shares
  leading coordinates with the filters. Prove aw on the left, wa on the right,
  and at most n s searches of at most K_q K_q' vertices each. On positive
  periods E,E' test membership and L,R are raw acceptance. The printed test
  w ≠ ε and ((E && L) xor (E' && R)) can miss singleton periods and can
  compare an ineligible left pair with an eligible right one. The proposed
  correction tests E && E' && (L xor R) even at ε. Prove the shift stability
  gate from exhaustion. These two tests are not presumed equivalent.
* Appendix 109–163, 175–185 → `powersAt`, `orbit`, `readCopy`. From reachable
  q retain one positive name per eligible prepared endpoint. Prove coverage
  and at most n max K_q candidates. Scan K_q copies of length at most K_q.
  State zero initializes only. Prove the positive cutoff for each fixed base
  and ordinary substitution of final bits under shift stability. Full-mode
  substitution at line 125 lacks the leading return.
* Appendix 165–186 and appendix/learning.tex 19–21 → `failure`, `firstFailure`,
  `Run`. On a mismatch prove the two actual pairs legal, equal as streams,
  oriented and short. Include all joins, repetitions, copies, tests and exits
  in total work. A fold stores its hit before declining the next iteration.
  Passing both phases yields yes. Full-mode completeness is disputed.
* Sections/saturation.tex 14–18 → `decision`. The representative procedure
  is available directly. The general existence claim also permits a uniform
  composition of charged folds on the complete input table. Prove preservation
  under ordered tabulation and polynomial bounds for its size and processing.
-/

set_option autoImplicit false

namespace Formalization69BohnIcalp25Automa.Program

open Arlib.Computation
open Model.Operations
open Model.Operations renaming Task → WorkM

variable {α V : Type}

abbrev Entry (α V : Type) := V × List α
abbrev Hit (α : Type) := Option (Result α)

structure Search (α V : Type) where
  seen : List (Entry α V)
  queue : List (Entry α V)
  hit : Hit α

/-- Visit entries in order and preserve the first terminal value. -/
def firstFailure (xs : List V) (check : V → WorkM (Hit α)) : WorkM (Hit α) :=
  Charged.foldlWhile (fun found x => do
    visit
    match ← inspect found with
    | some _ => pure none
    | none => pure (some (← check x))) xs none

def discover [DecidableEq V] (observe : V → List α → WorkM (Hit α))
    (s : Search α V) (v : V) (w : List α) : WorkM (Search α V) := do
  let known ← Charged.foldlWhile (fun found e => do
    visit
    if ← test found then pure none else pure (some (← same v e.1))) s.seen false
  if ← test known then pure s else
    let seen ← push (v, w) s.seen
    let hit ← observe v w
    match ← inspect hit with
    | some _ => pure ⟨seen, s.queue, hit⟩
    | none => pure ⟨seen, ← enqueue s.queue (v, w), none⟩

def expand [DecidableEq V] (letters : List α) (step : V → α → WorkM V)
    (observe : V → List α → WorkM (Hit α)) (s : Search α V) (e : Entry α V) :
    WorkM (Search α V) :=
  Charged.foldlWhile (fun acc a => do
    visit
    match ← inspect acc.hit with
    | some _ => pure none
    | none =>
      let v ← step e.1 a
      let w ← Model.Operations.join e.2 [a]
      pure (some (← discover observe acc v w))) letters s

def explore [DecidableEq V] (letters : List α) (step : V → α → WorkM V)
    (observe : V → List α → WorkM (Hit α)) (root : V) (bound : ℕ)
    (nonemptyOnly : Bool) : WorkM (Search α V) := do
  let empty : Search α V := ⟨[], [], none⟩
  let seed ← if ← test nonemptyOnly then expand letters step observe empty (root, [])
             else discover observe empty root []
  let fuel ← indices bound
  Charged.foldlWhile (fun s _ => do
    visit
    match ← inspect s.hit with
    | some _ => pure none
    | none =>
      match ← pop s.queue with
      | none => pure none
      | some (e, tail) =>
        pure (some (← expand letters step observe {s with queue := tail} e))) fuel seed

/-- Construct both positive periods and pay for writing the four words.
The empty-period branches must be unreachable at both call sites. -/
def failure (left : Bool) (u x v y : List α) : WorkM (Hit α) := do
  match ← positive x with
  | none => pure none
  | some a =>
    match ← positive y with
    | none => pure none
    | some b =>
      copyOut u
      copyOut x
      copyOut v
      copyOut y
      if ← test left then pure (some (.no (u, a) (v, b)))
      else pure (some (.no (v, b) (u, a)))

abbrev Prepared (F : FDFA α) (q : Fin F.n) := Fin (F.size q) × Fin F.n

def preparedStart (F : FDFA α) (q : Fin F.n) : WorkM (Prepared F q) := do
  pure (← start (F.initial q), q)

def preparedStep (F : FDFA α) (q : Fin F.n) (p : Prepared F q) (a : α) :
    WorkM (Prepared F q) := do
  pure (← transition (F.advance q) p.1 a, ← transition F.step p.2 a)

def preparedSize (F : FDFA α) (q : Fin F.n) : WorkM ℕ := do
  product (← dimension F.n) (← dimension (F.size q))

/-- Reference filter used only on positive periods. -/
def eligible {n : ℕ} (m : Mode) (q t : Fin n) : WorkM Bool := do
  if ← same m Mode.full then pure true else same q t

def shiftTest (F : FDFA α) (m : Mode) (u : List α) (q q' : Fin F.n) (a : α)
    (z : Prepared F q × Prepared F q') (w : List α) : WorkM (Hit α) := do
  let right ← preparedStep F q' z.2 a
  let e ← eligible m q z.1.2
  let e' ← eligible m q' right.2
  let l ← finalBit (F.final q) z.1.1
  let r ← finalBit (F.final q') right.1
  let equalBits ← same l r
  let both ← test (e && e')
  if ← test (both && !equalBits) then
    let x ← push a w
    let v ← Model.Operations.join u [a]
    let y ← Model.Operations.join w [a]
    failure l u x v y
  else pure none

def shiftAt (F : FDFA α) (m : Mode) (letters : List α) (e : Entry α (Fin F.n))
    (a : α) : WorkM (Hit α) := do
  let q := e.1
  let q' ← transition F.step q a
  let left ← preparedStep F q (← preparedStart F q) a
  let right ← preparedStart F q'
  let bound ← product (← preparedSize F q) (← preparedSize F q')
  let search ← explore letters (fun z b => do
    pure (← preparedStep F q z.1 b, ← preparedStep F q' z.2 b))
    (shiftTest F m e.2 q q' a) (left, right) bound false
  pure search.hit

def readCopy (F : FDFA α) (q : Fin F.n) (x : List α) (p : Prepared F q) :
    WorkM (Prepared F q) :=
  Charged.foldl (fun state a => do
    visit
    preparedStep F q state a) x p

/-- Index i of the fold reads copy i+1, from the endpoint of the first i.
Only a positive index after reading contributes a final observation. -/
def orbit (F : FDFA α) (q : Fin F.n) (u x : List α) (bound : ℕ) : WorkM (Hit α) := do
  let root ← preparedStart F q
  let fuel ← indices bound
  let init : Prepared F q × Option Bool × Hit α := (root, none, none)
  let out ← Charged.foldlWhile (fun acc i => do
    visit
    match ← inspect acc.2.2 with
    | some _ => pure none
    | none =>
      let p ← readCopy F q x acc.1
      let b ← finalBit (F.final q) p.1
      match ← inspect acc.2.1 with
      | none => pure (some (p, some b, none))
      | some first =>
        if ← same b first then pure (some (p, some first, none))
        else
          let j ← successor i.val
          let y ← Charged.repeatFor (fun _ w => do
            visit
            Model.Operations.join x w) j []
          let hit ← failure first u x u y
          pure (some (p, some first, hit))) fuel init
  pure out.2.2

def powersAt (F : FDFA α) (m : Mode) (letters : List α) (e : Entry α (Fin F.n)) :
    WorkM (Hit α) := do
  let q := e.1
  let bound ← preparedSize F q
  let paths ← explore letters (preparedStep F q) (fun _ _ => pure none)
    (← preparedStart F q) bound true
  firstFailure paths.seen fun entry => do
    if ← eligible m q entry.1.2 then orbit F q e.2 entry.2 bound
    else pure none

/-- Corrected two-phase transcription. An exhausted full-mode scan can give
a false positive. No semantic conclusion is built into the returned value. -/
def Run [Fintype α] [LinearOrder α] (F : FDFA α) (m : Mode) : WorkM (Result α) := do
  let letters ← alphabet α
  let access ← explore letters (transition F.step) (fun _ _ => pure none)
    (← start F.start) (← dimension F.n) false
  let shift ← firstFailure access.seen fun e =>
    firstFailure letters (shiftAt F m letters e)
  match ← inspect shift with
  | some result => pure result
  | none =>
    let power ← firstFailure access.seen (powersAt F m letters)
    match ← inspect power with
    | some result => pure result
    | none => pure .yes

/-- Serialize the original tables in ascending state and letter order.
The header is n, s, leading start. Each leading row has s successors,
local size, progress start, then one final flag and s successors per progress
state. Thus the number of entries is 3 + ∑ q, (s+2 + k_q (1+s)).
The ordered alphabet is implicit in column indices. -/
def table [Fintype α] [LinearOrder α] (F : FDFA α) : WorkM (List ℕ) := do
  let letters ← alphabet α
  let qs ← indices F.n
  let n ← dimension F.n
  let s ← count letters
  let root ← start F.start
  let header ← enqueue (← enqueue (← push n []) s) root.val
  Charged.foldl (fun xs q => do
    visit
    let xs ← Charged.foldl (fun row a => do
      visit
      enqueue row (← transition F.step q a).val) letters xs
    let k ← dimension (F.size q)
    let first ← start (F.initial q)
    let xs ← enqueue (← enqueue xs k) first.val
    let states ← indices (F.size q)
    Charged.foldl (fun rows p => do
      visit
      let b ← finalBit (F.final q) p
      let row ← enqueue rows (if b then 1 else 0)
      Charged.foldl (fun row a => do
        visit
        enqueue row (← transition (F.advance q) p a).val) letters row) states xs) qs header

/-- One selection per mode, fixed before any alphabet or family is given.
`none` observes the actual appendix run. `some` permits a different uniform
Boolean algorithm on the full table, with nonzero front denoting yes. -/
def decision [Fintype α] [LinearOrder α] (F : FDFA α) (m : Mode)
    (choice : Option {p : Transform // Uniform p}) : WorkM Bool := do
  match ← inspect choice with
  | none => test (← Run F m).answer
  | some p =>
    let xs ← table F
    let ys ← p.val (← count xs) xs
    test (!(← same (← front ys) 0))

end Formalization69BohnIcalp25Automa.Program

#programSeal Formalization69BohnIcalp25Automa.Program
#executableModule Formalization69BohnIcalp25Automa.Model.Program
#surplusIn Formalization69BohnIcalp25Automa.Model.Program from
  Formalization69BohnIcalp25Automa.Program.Run Formalization69BohnIcalp25Automa.Program.decision
