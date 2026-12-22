import Formalization8ChechikIcalp26Stre.Model.Prelude
import Formalization8ChechikIcalp26Stre.Model.Operations
import Formalization8ChechikIcalp26Stre.Meta.CostSeal
import Formalization8ChechikIcalp26Stre.Meta.ModelClosure
import Mathlib.Data.Nat.Prime.Defs

/-!
# Deterministic streaming construction with explicit dependencies

* intro.tex 3–5 and prelim.tex 18–23 → `scan`, `degree`, `color`. Only
  the scan interpreter sees the replayable tape. Each edge supplies two
  endpoints. Show that counters recover the maximum including isolates.
* monotone.tex 12–26 → `findPrime`, `affine`, `fixBlock`, `prepare`.
  For nonempty residuals, search the closed interval, use base-p digits,
  enumerate candidate blocks and sum conflict numerators over uniform
  suffixes. Increasing numeric order on fixed-length big-endian blocks
  resolves ties lexicographically. Clip the last block and use width one
  for p > n (proposed progress repair). Prove code injectivity, the common
  denominator, prime existence where needed, bounded blocks and counter
  widths. The final scan flags both endpoints. Edge minimization alone
  does not prove contraction. There is no separate offset block here.
  For example, on two 5-cycles joined by a matching, projection onto
  the cycle index gives five conflicts, within the bound six, yet blocks
  all ten vertices. The stronger two-block example has p=5, d=3, Δ=4
  and ten uncolored centers coded (0,i,i) and (0,i,i+1 mod 5), matched
  within each pair, each with private leaves colored 0,1,2. All first
  blocks average seven conflicts. After (0,0), the minimizing (0,3)
  blocks every center. Reachability from the blank start is open.
  At Δ=3, η=1/2 no prime exists, and at η=2/3, n=4 the only prime
  is 5, making the printed block length zero.
* alg.tex 19–36 → `preprocess`, `extendLoop`. Test u = 0 before shrinking,
  then the residual threshold or uΔ ≤ n respectively. Successive iterates
  are post-commit assignments. A safety limit of n updates exposes failure
  to progress. Prove the preprocessing exit, growth and geometric scan sum.
* alg.tex 134–144 → `colorExtend`, `initialBins`, `prune`, `feed`.
  Freeze the assignment and its ascending list U. Use m = floor(log₂(n/u)/400),
  M = 2^m and k = ceil(n/u). Empty labels mark inactive entries. Start
  with no exclusions. The proposed tracker stores at most k−1 positive
  counters and decrements on overflow. Prove observed-only candidates,
  coverage above local length/k, aggregate capacity and cumulative slack.
  The smaller bound ceil(s) in alg.tex 176 does not follow.
  At s = 3, eight distinct items all exceed frequency 8/9.
* alg.tex 67–98,147–155 and concentration.tex 4–16 → `hash`, `children`,
  `scorePairs`, `selectPair`, `refine`. Index the binary families by
  consecutive seeds, grouping m adjacent output bits. Materialize one
  provisional partition at a time. Maintain one signed score per active
  vertex per pair in a shared pass. Test the full child cap and pruned
  slack at t+1 before simultaneous relabeling. The first passing pair
  wins. Raise the newly bad fraction to power 18 for the strict test
  against s^(-1/9), using the active denominator. Prove the index law,
  score identity, good-pair existence and cumulative residual bound.
* alg.tex 101–112,158–160 and 38–41 → `collect`, `greedy`, `finish`.
  Extension stores internal edges, final completion stores incident edges.
  Erase assigned colors. Ascending first-fit exposes empty lists. Establish
  list sizes, commitment preservation and storage for both calls separately.
* `Access` supplies only finite scalar rounding (prelim.tex 20, alg.tex
  19–21,55–61) and binary size/bit access (prelim.tex 57–75). Implementations
  are missing. `AccessSpec` and `LocalCost` are obligations for one fixed
  choice, including all generation and comparison scratch. No real or
  sampled value is passed to the program. Exact dependence on arbitrary
  η, the rounded slack test and equality cases require justification.
* `live` scopes retained data, `stage` accounts for a transient result.
  List operations denote finite table updates, filters and set operations.
  Ranges in bounded iteration use a cursor. Old and new tables can coexist.
  Prove that the displayed workspaces cover all intermediate computations,
  including arithmetic, current edge, loop control and final decoding.
  Each scan counts once. No running-time bound is claimed.
-/

set_option autoImplicit false

namespace Formalization8ChechikIcalp26Stre.Program

open Arlib.Computation (Charged)
open Model.Operations

instance : Encoding Scalar where
  bits
    | .extra Δ | .halfExtra Δ => 3 + bits Δ
    | .residual n Δ => 3 + bits (n, Δ)
    | .cap a Δ M t | .slack a Δ M t => 3 + bits (a, Δ, M) + t + 1
    | .scaledCap u K Δ M t => 3 + bits (u, K, Δ, M) + t + 1

structure Access where
  scalar : Scalar → Work ℕ
  count : BinaryParams → Work ℕ
  bit : BinaryParams × ℕ × ℕ → Work Bool

abbrev Edge := ℕ × ℕ
abbrev Assignment := List (Option ℕ)
abbrev Scanner := {S : Type} → [Encoding S] → S → (S → Edge → Work S) → Work S
abbrev Procedure := (n : ℕ) → Scanner → Work (Answer n)

def live {α β : Type} [Encoding α] (x : α) (body : Work β) : Work β := do
  retain x
  let r ← body
  release x
  pure r

def stage {α : Type} [Encoding α] (x : α) : Work α :=
  live x (pure x)

def scan {n : ℕ} (σ : List (Sym2 (Fin n))) : Scanner := fun {_} _ init update => do
  beginScan
  live init <| Charged.foldl (fun s e => do
    let edge := ((Sym2.lift ⟨min, min_comm⟩ e).val, (Sym2.lift ⟨max, max_comm⟩ e).val)
    live (s, edge) do
      let next ← update s edge
      stage next) σ init

def degree (read : Scanner) (n : ℕ) : Work ℕ := do
  let counts ← read (List.replicate n 0) fun cs (v, w) =>
    stage ((cs.set v (cs[v]?.getD 0 + 1)).set w (cs[w]?.getD 0 + 1))
  live counts (stage (counts.foldl max 0))

def vertices (φ : Assignment) : List ℕ :=
  (List.range φ.length).filter fun v => (φ[v]?.join).isNone

def findPrime (lo K : ℕ) : Work (Option ℕ) :=
  live (lo, K) <| Charged.repeatWhile (fun i p => do
    if ← stage p.isSome then return none
    let x := lo + i
    live (i, x, x * x) do
      if ← stage (decide (Nat.Prime x)) then return some (some x)
      return some none) (K + 1 - lo) none

/-- Fixed length and leading zeros are significant in both codes and seeds. -/
def digits (p d x : ℕ) : List ℕ :=
  (List.range d).map fun i => x / p ^ (d - 1 - i) % p

def affine (p d : ℕ) (seed : List ℕ) (v : ℕ) : Work ℕ := do
  let code := digits p d v
  let products := seed.zipWith (· * ·) code
  let total := products.sum + seed[d]?.getD 0
  live (v, p ^ d, code, products, total) <| stage (total % p)

def tentative (p d : ℕ) (seed : List ℕ) (φ : Assignment) (v : ℕ) : Work ℕ :=
  match φ[v]?.join with
  | some c => stage c
  | none => affine p d seed v

def conflict (p d : ℕ) (seed : List ℕ) (φ : Assignment) (e : Edge) : Work Bool :=
  live seed do
    let a ← tentative p d seed φ e.1
    live a do
      let b ← tentative p d seed φ e.2
      live b <| stage (((φ[e.1]?.join).isNone || (φ[e.2]?.join).isNone) && a == b)

def fixBlock (read : Scanner) (φ : Assignment) (p d : ℕ) (fixed : List ℕ) :
    Work (List ℕ) := do
  let b := min (d + 1 - fixed.length) (max 1 (Nat.log p φ.length))
  let r := d + 1 - fixed.length - b
  let B := p ^ b
  live (fixed, b, r, B, p ^ r) do
    let scores ← read (List.replicate B 0) fun sums e =>
      Charged.repeatFor (fun z acc => live (z, acc) do
        let head := fixed ++ digits p b z
        let hits ← live head <| Charged.repeatFor (fun j a => live (j, a) do
          let yes ← conflict p d (head ++ digits p r j) φ e
          stage (if yes then a + 1 else a)) (p ^ r) 0
        live hits <| stage (acc.set z (acc[z]?.getD 0 + hits))) B sums
    live scores do
      let best ← Charged.repeatFor (fun z best => live (z, best) do
        if ← stage (decide (scores[z]?.getD 0 < scores[best]?.getD 0)) then return z
        return best) B 0
      stage (fixed ++ digits p b best)

def prepare (read : Scanner) (φ : Assignment) (p : ℕ) : Work (Option Assignment) := do
  let d := Nat.clog p φ.length
  live (φ, p, d) do
    let seed ← Charged.repeatWhile (fun i fixed => live (i, fixed) do
      if ← stage (fixed.length == d + 1) then return none
      return some (← fixBlock read φ p d fixed)) (d + 1) ([] : List ℕ)
    if ← stage (seed.length != d + 1) then return none
    live seed do
      let flags ← read (List.replicate φ.length false) fun flags (v, w) => do
        if ← conflict p d seed φ (v, w) then
          return ← stage ((flags.set v (φ[v]?.join).isNone).set w (φ[w]?.join).isNone)
        return flags
      live flags do
        let committed ← Charged.repeatFor (fun v out => live (v, out) do
          if ← stage (flags[v]?.getD false) then return out
          let c ← tentative p d seed φ v
          live c (stage (out.set v (some c)))) φ.length φ
        stage (some committed)

def preprocess (read : Scanner) (φ : Assignment) (lo K limit : ℕ) :
    Work (Option Assignment) := do
  let result ← Charged.repeatWhile (fun i state => live (i, state) do
    match state with
    | none => return none
    | some a =>
      let U ← stage (vertices a)
      if ← stage (U.isEmpty || decide (U.length ≤ limit)) then return none
      match ← findPrime lo K with
      | none => return some none
      | some p => return some (← prepare read a p)) φ.length (some φ)
  match result with
  | none => return none
  | some a => live a do
    let U ← stage (vertices a)
    if ← stage (decide (U.length ≤ limit)) then return result
    return none

/-- Parent labels on all vertex names, on all colors, then the per-vertex F.
Only the uncolored vertices can have a live vertex label. -/
abbrev Bins := Assignment × Assignment × List (List ℕ)

def initialBins (φ : Assignment) (K : ℕ) : Bins :=
  (φ.map (fun c => if c.isNone then some 0 else none),
   List.replicate K (some 0), List.replicate φ.length [])

def active (B : Bins) : List ℕ :=
  (List.range B.1.length).filter fun v => (B.1[v]?.join).isSome

def paired (B : Bins) (v c : ℕ) : Bool :=
  (B.1[v]?.join).isSome && B.1[v]?.join == B.2.1[c]?.join

def allowed (B : Bins) (v c : ℕ) : Bool :=
  paired B v c && !(B.2.2[v]?.getD []).contains c

def localList (B : Bins) (v : ℕ) : List ℕ :=
  (List.range B.2.1.length).filter (allowed B v)

abbrev Tracker := List (ℕ × ℕ)

def feed (k c : ℕ) (T : Tracker) : Tracker :=
  if T.any (fun t => t.1 == c) then
    T.map fun t => if t.1 == c then (c, t.2 + 1) else t
  else if T.length + 1 < k then (c, 1) :: T
  else T.filterMap fun t => if t.2 > 1 then some (t.1, t.2 - 1) else none

def track (φ : Assignment) (B : Bins) (k v w : ℕ) (T : List Tracker) :
    Work (List Tracker) := do
  match φ[w]?.join with
  | none => return T
  | some c =>
    if ← stage (allowed B v c) then return ← stage (T.set v (feed k c (T[v]?.getD [])))
    return T

def prune (read : Scanner) (φ : Assignment) (B : Bins) (k : ℕ) : Work Bins :=
  live (B, k) do
    let T ← read (List.replicate φ.length ([] : Tracker)) fun ts (v, w) => do
      let ts' ← track φ B k v w ts
      live ts' (track φ B k w v ts')
    live T <| stage (B.1, B.2.1, B.2.2.zipWith (fun F t => F ++ t.map Prod.fst) T)

/-- N log₂ M bits, 10 log₂ M specified outputs and reciprocal ε. -/
def binaryParams (N m : ℕ) : BinaryParams :=
  (N * m, 10 * m, (10 * (2 ^ m) ^ 5) ^ 10)

def hash (D : Access) (N m i x : ℕ) : Work ℕ :=
  live (binaryParams N m, i, x) <| Charged.repeatFor (fun j a =>
    live (j, a, x * m + j) do
      let b ← D.bit (binaryParams N m, i, x * m + j)
      live b (stage (2 * a + b.toNat))) m 0

/-- Append a digit to the parent label. Inactive entries are left alone. -/
def splitLabels (D : Access) (labels : Assignment) (domain : List ℕ) (m i : ℕ) :
    Work Assignment :=
  live (domain, m, i) <| Charged.repeatFor (fun x out => live (x, out) do
    let v := domain[x]?.getD 0
    match labels[v]?.join with
    | none => return out
    | some parent =>
      let j ← hash D domain.length m i x
      live (v, parent, j) <| stage (out.set v (some (parent * 2 ^ m + j)))) domain.length labels

def children (D : Access) (U : List ℕ) (B : Bins) (m : ℕ) (pair : ℕ × ℕ) :
    Work Bins := do
  let bins ← splitLabels D B.1 U m pair.1
  live bins do
    let colors ← splitLabels D B.2.1 (List.range B.2.1.length) m pair.2
    stage (bins, colors, B.2.2)

abbrev Row := List (ℕ × ℤ)
abbrev Scores := List Row

def sameBin (B : Bins) (v w : ℕ) : Bool :=
  (B.1[v]?.join).isSome && B.1[v]?.join == B.1[w]?.join

def decrement (φ : Assignment) (C : Bins) (v w : ℕ) : Bool :=
  match φ[w]?.join with
  | none => sameBin C v w
  | some c => allowed C v c

def adjust (φ : Assignment) (C : Bins) (e : Edge) (row : Row) : Row :=
  row.map fun (v, z) =>
    if (v == e.1 && decrement φ C v e.2) || (v == e.2 && decrement φ C v e.1)
    then (v, z - 1) else (v, z)

/-- Row i*h₂+j uses vertex seed i and color seed j. The only scan here
updates the complete table, including negative scores. -/
def scorePairs (D : Access) (read : Scanner) (φ : Assignment) (U : List ℕ)
    (B : Bins) (m h₁ h₂ : ℕ) : Work Scores := do
  let A := active B
  let colors := List.range B.2.1.length
  live (A, colors, h₁, h₂, h₁ * h₂) do
    let init ← Charged.repeatFor (fun r table => live (r, table) do
      let C ← children D U B m (r / h₂, r % h₂)
      live C do
        let row : Row := A.map fun v => (v, (colors.countP (allowed C v) : ℤ))
        stage (table ++ [row])) (h₁ * h₂) ([] : Scores)
    read init fun table e =>
      Charged.repeatFor (fun r acc => live (r, acc) do
        let C ← children D U B m (r / h₂, r % h₂)
        live C <| stage (acc.set r (adjust φ C e (table[r]?.getD [])))) table.length table

def failures (C : Bins) (cap floorScore : ℕ) (row : Row) : List ℕ :=
  row.filterMap fun (v, z) =>
    if z < (floorScore : ℤ) || C.2.1.count (C.1[v]?.join) > cap then some v else none

def commit (C : Bins) (bad : List ℕ) (cap : ℕ) : Bins :=
  ((List.range C.1.length).map (fun v => if bad.contains v then none else C.1[v]?.join),
   C.2.1.map (fun i => if C.2.1.count i > cap then none else i), C.2.2)

/-- For a nonempty active set of size a, bad/a < (n/u)^(-1/18). -/
def selectPair (D : Access) (U : List ℕ) (B : Bins) (m h₂ cap floorScore : ℕ)
    (scores : Scores) : Work (Option Bins) :=
  live (scores, cap, floorScore) <| Charged.repeatWhile (fun r chosen => live (r, chosen) do
    if ← stage chosen.isSome then return none
    let C ← children D U B m (r / h₂, r % h₂)
    live C do
      let row := scores[r]?.getD []
      let bad := failures C cap floorScore row
      let lhs := bad.length ^ 18 * B.1.length
      let rhs := row.length ^ 18 * U.length
      live (bad, lhs, rhs) do
        if ← stage (decide (lhs < rhs)) then
          return some (← stage (some (commit C bad cap)))
        return some none) scores.length (none : Option Bins)

def refine (D : Access) (read : Scanner) (φ : Assignment) (U : List ℕ)
    (B : Bins) (Δ q m t : ℕ) : Work (Option Bins) := do
  let k := (φ.length + U.length - 1) / U.length
  let P ← prune read φ B k
  let K := Δ + q
  let M := 2 ^ m
  let p₁ := binaryParams U.length m
  let p₂ := binaryParams K m
  live (P, p₁, p₂, k, M) do
    let h₁ ← D.count p₁
    let h₂ ← live h₁ (D.count p₂)
    if ← stage (h₁ == 0 || h₂ == 0) then return none
    live (h₁, h₂, Scalar.cap K Δ M (t+1), Scalar.slack q Δ M (t+1)) do
      let cap ← D.scalar (.cap K Δ M (t+1))
      let floorScore ← live cap (D.scalar (.slack q Δ M (t+1)))
      live (cap, floorScore) do
        let scores ← scorePairs D read φ U P m h₁ h₂
        selectPair D U P m h₂ cap floorScore scores

/-- Ready at depth t before any pruning at t. -/
def ready (D : Access) (n u K Δ m t : ℕ) (B : Bins) : Work Bool := do
  if ← stage (← stage (active B)).isEmpty then return true
  let query := Scalar.scaledCap u K Δ (2 ^ m) t
  live query do
    let x ← D.scalar query
    live x (stage (decide (x ≤ n)))

def splitLoop (D : Access) (read : Scanner) (φ : Assignment) (U : List ℕ)
    (Δ q m : ℕ) : Work (Option Bins) := do
  let K := Δ + q
  let init := initialBins φ K
  -- Testing again at t = n after an early break would evaluate an unused
  -- threshold and would need cap monotonicity even to interpret the exit.
  live init <| Charged.repeatWhile (fun t state => live (t, state) do
    match state with
    | none => return none
    | some B =>
      if ← ready D φ.length U.length K Δ m t B then return none
      if ← stage (t == φ.length || m == 0 || decide (Δ ≤ 2)) then return some none
      return some (← refine D read φ U B Δ q m t)) (φ.length + 1) (some init)

abbrev Lists := List (List ℕ)
abbrev Stored := Lists × List Edge

def eraseNeighbor (φ : Assignment) (L : Lists) (v w : ℕ) : Lists :=
  match φ[w]?.join with
  | none => L
  | some c => L.set v ((L[v]?.getD []).erase c)

/-- With incident = false retain only active within-bin edges. With incident
= true the bins have been reset to a single full-palette residual bin. -/
def collect (read : Scanner) (φ : Assignment) (B : Bins) (incident : Bool) :
    Work Stored := do
  let ids := List.range φ.length
  let colors := List.range B.2.1.length
  let L ← live (ids, colors) <| stage (ids.map (localList B))
  read (L, ([] : List Edge)) fun (lists, edges) (v, w) => do
    let keep ← stage (if incident then
        (B.1[v]?.join).isSome || (B.1[w]?.join).isSome else sameBin B v w)
    live keep do
      let first ← stage (eraseNeighbor φ lists v w)
      live first <| stage (eraseNeighbor φ first w v,
        if keep then (v, w) :: edges else edges)

def blocked (a : Assignment) (edges : List Edge) (v c : ℕ) : Bool :=
  edges.any fun e =>
    (e.1 == v && a[e.2]?.join == some c) || (e.2 == v && a[e.1]?.join == some c)

def greedy (φ : Assignment) (A : List ℕ) (S : Stored) : Work (Option Assignment) :=
  live (A, S) <| Charged.foldlWhile (fun state v => live (state, v) do
    match state with
    | none => return none
    | some a =>
      let choice ← stage ((S.1[v]?.getD []).find? fun c => !blocked a S.2 v c)
      match choice with
      | none => return some none
      | some c => return some (← stage (some (a.set v (some c))))) A (some φ)

/-- Both collection modes operate on the same incoming assignment. -/
def finish (read : Scanner) (φ : Assignment) (B : Bins) (incident : Bool) :
    Work (Option Assignment) :=
  live (φ, B, incident) do
    let S ← collect read φ B incident
    greedy φ (active B) S

def colorExtend (D : Access) (read : Scanner) (φ : Assignment) (Δ q : ℕ) :
    Work (Option Assignment) := do
  let U ← stage (vertices φ)
  if ← stage U.isEmpty then return some φ
  if ← stage (decide (Δ ≤ 1)) then return none
  let m := Nat.log 2 (φ.length / U.length) / 400
  live (φ, U, U.length, m, 2 ^ m) do
    match ← splitLoop D read φ U Δ q m with
    | none => return none
    | some B => finish read φ B false

def extendLoop (D : Access) (read : Scanner) (φ : Assignment) (Δ q : ℕ) :
    Work (Option Assignment) :=
  Charged.repeatWhile (fun i state => live (i, state) do
    match state with
    | none => return none
    | some a =>
      let U ← stage (vertices a)
      if ← stage U.isEmpty then return none
      let volume ← stage (U.length * Δ)
      if ← stage (decide (volume ≤ φ.length)) then return none
      if ← stage (i == φ.length) then return some none
      return some (← colorExtend D read a Δ q)) (φ.length + 1) (some φ)

def phases (D : Access) (read : Scanner) (φ : Assignment) (Δ q : ℕ) :
    Work (Option Assignment) := do
  if ← stage φ.isEmpty then return some φ
  -- A nonempty edgeless graph and a graph of degree one both obstruct success.
  if ← stage (Δ == 0 || Δ == 1) then return none
  let K := Δ + q
  live (K, Scalar.halfExtra Δ, Scalar.residual φ.length Δ) do
    let lo := Δ + (← D.scalar (.halfExtra Δ))
    let limit ← live lo (D.scalar (.residual φ.length Δ))
    let first ← live (lo, limit) (preprocess read φ lo K limit)
    match first with
    | none => return none
    | some a =>
      match ← live a (extendLoop D read a Δ q) with
      | none => return none
      | some b => live b do
        if ← stage (← stage (vertices b)).isEmpty then return some b
        finish read b (initialBins b K) true

/-- Materialize and keep the output table. The decoder captures just this
table. In particular it cannot consult the scanner after termination. -/
def output (n : ℕ) (result : Option Assignment) : Work (Answer n) := do
  match result with
  | none =>
    retain false
    return none
  | some a => live a do
    if ← stage (a.length == n && a.all Option.isSome) then
      let data := a.map (fun c => c.getD 0)
      retain (true, data)
      return some (fun v => data[v.val]?.getD 0)
    retain false
    return none

def color (D : Access) : Procedure := fun n read => do
  let Δ ← degree read n
  live (Δ, Scalar.extra Δ) do
    let q ← D.scalar (.extra Δ)
    let blank : Assignment := List.replicate n none
    live (q, blank) do
      let result ← phases D read blank Δ q
      output n result

def run (A : Procedure) (n : ℕ) (σ : List (Sym2 (Fin n))) : Work (Answer n) :=
  A n (scan σ)

end Formalization8ChechikIcalp26Stre.Program

#programSeal Formalization8ChechikIcalp26Stre.Program
#executableModule Formalization8ChechikIcalp26Stre.Model.Program
#surplusIn Formalization8ChechikIcalp26Stre.Model.Program from
  Formalization8ChechikIcalp26Stre.Program.color Formalization8ChechikIcalp26Stre.Program.run
