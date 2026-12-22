import Mathlib.Data.Real.Basic

/-!
main_2_.tex:233–244 and 147. Each list is in arrival order. A policy observes only
loads, the previous maximum active processing time, and the new job. True selects
machine one. Both scenario contributions go to that same machine. Jobs outside
both scenarios change nothing. Offline generates all assignments by independent
Boolean choices at every position, with no restriction on how choices are made.
-/
namespace Formalization44ErgenEsa25Makespa
noncomputable section
structure Job where
 p : ℝ
 hp : 0 ≤ p
 a : Bool
 b : Bool

structure State where
 x : ℝ
 y : ℝ
 z : ℝ
 w : ℝ
 k : ℝ

def start : State := ⟨0,0,0,0,0⟩
def span (s : State) := max (max s.x s.y) (max s.z s.w)
def step (s : State) (j : Job) (first : Bool) : State :=
 let u := if j.a then j.p else 0
 let v := if j.b then j.p else 0
 let m := if j.a || j.b then max s.k j.p else s.k
 if first then ⟨s.x+u,s.y+v,s.z,s.w,m⟩ else ⟨s.x,s.y,s.z+u,s.w+v,m⟩

abbrev Policy := State → Job → Bool
def run (f : Policy) (js : List Job) :=
 js.foldl (fun s j => step s j (f s j)) start

/-- All assignments of this job sequence, including choices made with hindsight. -/
inductive Offline : List Job → State → Prop where
 | init : Offline [] start
 | snoc {js s} (j : Job) (b : Bool) : Offline js s → Offline (js ++ [j]) (step s j b)

end
end Formalization44ErgenEsa25Makespa
