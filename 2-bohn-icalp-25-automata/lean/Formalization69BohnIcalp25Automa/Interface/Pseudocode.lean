import Formalization69BohnIcalp25Automa.Interface.Encoding
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Sort

/-!
# The result of the representative procedure

The two definitions serve different proofs. An ordered dictionary retains its
history even when sealed. Iterating over it is work, and two histories with
the same keys can give different terms. Here `Program` uses a list of labelled
discoveries. `Search.visited` takes the `Finset` quotient for extensional
membership and coverage arguments. The FIFO and reverse discovery order still
matter for the exact first witness. This distinction is independent of
computability. Only `Program.Run` accounts for work. The intended comparison
is equality of `run` with `Interface.runResult`, including both payloads,
before projecting `answer`.

## Correspondence with the appendix

The right column names declarations in `Program`.

| Paper step | Pseudocode | Program |
| --- | --- | --- |
| Preliminaries 21, 52–55, appendix/saturation.tex 8, 88, 103 | `access`, `prepared`, `preparedSize` | `Run`, `explore`, `preparedStart`, `preparedStep`, `preparedSize` |
| Reference languages 12–16, 33–35 | `eligible` | `eligible` |
| Outer shift loop 87–88 | `shifts`, `shiftAt` | `Run`, `firstFailure`, `shiftAt` |
| Left and right derivatives 92–98 | `leftDerivative`, `rightDerivative` | `shiftAt`, `shiftTest` |
| Disagreement 92–103 | `printedShift`, `guardedShift`, `shiftTest`, `explore` | `shiftTest`, `explore`, `expand`, `discover` |
| Shift failure 99–103, 173–177 | `shiftFailure`, `failure` | `shiftTest`, `failure` |
| Gate 165, 175, 182 | `powerPhase` | `Run` |
| Representatives 146, 155–157, 182–183 | `powersAt` | `powersAt`, `explore`, `firstFailure` |
| Positive scan 159–162, 178–184 | `orbit`, `DFA.evalFrom` | `orbit`, `readCopy` |
| Power failure 178–179, 184 | `powerFailure`, `failure` | `orbit`, `failure` |
| Exhaustion 181–185 | `exhaustion`, `run`, `answer` | `Run`, `decision` with `none` |

MODEL: At 92–99 the program replaces the printed positive-suffix symmetric
difference by a jointly guarded test including ε. The printed predicate is
recorded separately. Neither equivalence of the tests nor completeness of
the repair is assumed.

MODEL: At 33–35 and 155–157 the program seeks positive names even for returns
to the start. The filter applies only to positive periods. The lazy product
uses the full prepared size for the scan, comparing copies 1 through that
size with the first, without the extra recurrence check described at 159–162.

The alignment argument at 53–78 is proof only. Exhaustion says nothing here
about universal agreement. In particular, full eligibility does not imply the
leading return used at 125. The alternative table algorithms allowed by
`Program.decision` are outside the appendix procedure.
-/

set_option autoImplicit false

namespace Formalization69BohnIcalp25Automa.Interface.Pseudocode

variable {α V S : Type}

/-- A declining step leaves the previous state intact. Store a hit in a
successful step so it survives termination, even on the last iteration. -/
noncomputable def scan (step : S → V → Option S) : List V → S → S
  | [], s => s
  | x :: xs, s =>
    match step s x with
    | none => s
    | some next => scan step xs next

structure Search (α V : Type) where
  seen : List (V × List α)
  queue : List (V × List α)
  hit : Option (Result α)

noncomputable def Search.visited [DecidableEq V] (s : Search α V) : Finset V :=
  (s.seen.map Prod.fst).toFinset

noncomputable def discover [DecidableEq V] (observe : V → List α → Option (Result α))
    (s : Search α V) (v : V) (w : List α) : Search α V :=
  if v ∈ s.visited then s else
    let seen := (v, w) :: s.seen
    match observe v w with
    | some result => ⟨seen, s.queue, some result⟩
    | none => ⟨seen, s.queue ++ [(v, w)], none⟩

noncomputable def expand [DecidableEq V] (letters : List α) (step : V → α → V)
    (observe : V → List α → Option (Result α)) (s : Search α V) (e : V × List α) :
    Search α V :=
  scan (fun acc a =>
    match acc.hit with
    | some _ => none
    | none => some (discover observe acc (step e.1 a) (e.2 ++ [a]))) letters s

/-- Ordinary exploration observes the root at ε. Positive exploration starts
with outgoing edges, leaving the root available for a positive return. -/
noncomputable def explore [DecidableEq V] (letters : List α) (step : V → α → V)
    (observe : V → List α → Option (Result α)) (root : V) (bound : ℕ)
    (nonemptyOnly : Bool) : Search α V :=
  let empty : Search α V := ⟨[], [], none⟩
  let seed := if nonemptyOnly then expand letters step observe empty (root, [])
              else discover observe empty root []
  scan (fun s _ =>
    match s.hit, s.queue with
    | none, e :: tail => some (expand letters step observe {s with queue := tail} e)
    | _, _ => none) (List.finRange bound) seed

noncomputable def access (F : FDFA α) (letters : List α) : List (Fin F.n × List α) :=
  (explore letters F.T.step (fun _ _ => none) F.T.start F.n false).seen

/-- Track the leading endpoint from q without filtering raw progress finality. -/
noncomputable def prepared (F : FDFA α) (q : Fin F.n) :
    DFA α (Fin (F.size q) × Fin F.n) :=
  (F.D q).inter { F.T with start := q, accept := Set.univ }

noncomputable def preparedSize (F : FDFA α) (q : Fin F.n) : ℕ :=
  F.n * F.size q

noncomputable def eligible {n : ℕ} (m : Mode) (q t : Fin n) : Bool :=
  if m = .full then true else decide (q = t)

/-- Keep both empty-period branches of the program. On a mismatch the left
bit determines which of the two positive representations comes first. -/
noncomputable def failure (left : Bool) (u x v y : List α) : Option (Result α) :=
  match x, y with
  | a :: w, b :: z =>
    let r := consRep u a w
    let t := consRep v b z
    some (if left then .no r t else .no t r)
  | _, _ => none

/-! ## Shift search -/

/-- Appendix 92–99, for comparison only. The two intersections can disagree
when just one representation is eligible. -/
noncomputable def printedShift (w : List α) (e e' l r : Bool) : Bool :=
  !w.isEmpty && Bool.xor (e && l) (e' && r)

/-- Both periods contain the shifted letter, including when the suffix is ε. -/
noncomputable def guardedShift (e e' l r : Bool) : Bool :=
  e && e' && Bool.xor l r

/-- Advance the left progress and filter starts before reading the suffix. -/
noncomputable def leftDerivative (F : FDFA α) (q : Fin F.n) (a : α) :
    Fin (F.size q) × Fin F.n :=
  (prepared F q).step (prepared F q).start a

/-- Apply the trailing letter only for the right observations after the suffix. -/
noncomputable def rightDerivative (F : FDFA α) (q' : Fin F.n) (a : α)
    (p : Fin (F.size q') × Fin F.n) : Fin (F.size q') × Fin F.n :=
  (prepared F q').step p a

noncomputable def shiftFailure (left : Bool) (u : List α) (a : α) (w : List α) :
    Option (Result α) :=
  failure left u (a :: w) (u ++ [a]) (w ++ [a])

noncomputable def shiftTest (F : FDFA α) (m : Mode) (u : List α) (q q' : Fin F.n)
    (a : α) (z : (Fin (F.size q) × Fin F.n) × (Fin (F.size q') × Fin F.n))
    (w : List α) : Option (Result α) :=
  let right := rightDerivative F q' a z.2
  let e := eligible m q z.1.2
  let e' := eligible m q' right.2
  let l := F.final q z.1.1
  let r := F.final q' right.1
  if guardedShift e e' l r then shiftFailure l u a w else none

noncomputable def shiftAt (F : FDFA α) (m : Mode) (letters : List α)
    (entry : Fin F.n × List α) (a : α) : Option (Result α) :=
  let q := entry.1
  let q' := F.T.step q a
  let root := (leftDerivative F q a, (prepared F q').start)
  let bound := preparedSize F q * preparedSize F q'
  let joint := (prepared F q).inter (prepared F q')
  (explore letters joint.step (shiftTest F m entry.2 q q' a) root bound false).hit

/-- Visit each accessible state in reverse discovery order and each letter
in ascending order, stopping at the first mismatch. -/
noncomputable def shifts (F : FDFA α) (m : Mode) (letters : List α)
    (entries : List (Fin F.n × List α)) : Option (Result α) :=
  entries.findSome? fun e => letters.findSome? (shiftAt F m letters e)

/-! ## Positive representatives and their powers -/

/-- The mismatching exponents before orientation are 1 and j. -/
noncomputable def powerFailure (first : Bool) (u x : List α) (j : ℕ) :
    Option (Result α) :=
  failure first u x u (List.replicate j x).flatten

/-- Read one whole copy from the previous endpoint. The start supplies no
bit. Index i of the scan observes exponent i + 1. -/
noncomputable def orbit (F : FDFA α) (q : Fin F.n) (u x : List α) (bound : ℕ) :
    Option (Result α) :=
  let d := prepared F q
  let init : (Fin (F.size q) × Fin F.n) × Option Bool × Option (Result α) :=
    (d.start, none, none)
  let out := scan (fun acc i =>
    match acc.2.2 with
    | some _ => none
    | none =>
      let p := d.evalFrom acc.1 x
      let b := F.final q p.1
      match acc.2.1 with
      | none => some (p, some b, none)
      | some first =>
        let hit := if b = first then none else powerFailure first u x (i.val + 1)
        some (p, some first, hit)) (List.finRange bound) init
  out.2.2

/-- Only positively reached endpoints contribute candidates. Test the
leading coordinate of each before scanning its representative. -/
noncomputable def powersAt (F : FDFA α) (m : Mode) (letters : List α)
    (entry : Fin F.n × List α) : Option (Result α) :=
  let q := entry.1
  let d := prepared F q
  let bound := preparedSize F q
  let paths := explore letters d.step (fun _ _ => none) d.start bound true
  paths.seen.findSome? fun path =>
    if eligible m q path.1.2 then orbit F q entry.2 path.2 bound else none

/-- An exhausted power scan gives the procedure's yes answer. -/
noncomputable def exhaustion (power : Option (Result α)) : Result α :=
  power.getD .yes

/-- A shift witness terminates the run before any representative search. -/
noncomputable def powerPhase (F : FDFA α) (m : Mode) (letters : List α)
    (entries : List (Fin F.n × List α)) (shift : Option (Result α)) : Result α :=
  match shift with
  | some result => result
  | none => exhaustion (entries.findSome? (powersAt F m letters))

noncomputable def run [Fintype α] [LinearOrder α] (F : FDFA α) (m : Mode) : Result α :=
  let letters := Finset.univ.sort (α := α)
  let entries := access F letters
  powerPhase F m letters entries (shifts F m letters entries)

noncomputable def answer [Fintype α] [LinearOrder α] (F : FDFA α) (m : Mode) : Bool :=
  (run F m).answer

end Formalization69BohnIcalp25Automa.Interface.Pseudocode
