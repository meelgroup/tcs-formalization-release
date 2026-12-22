import Formalization44ErgenEsa25Makespa.Model.Prelude
import Mathlib.Tactic.Linarith
namespace Formalization44ErgenEsa25Makespa
noncomputable section
/-!
Alternative proof of thm:53ub. The first clause bounds a load by 5/3 times
one of three offline lower bounds. The other clauses make this condition
inductive. The policy tests the entire invariant, including the two extra
clauses. No correctness assumption on the printed dispatch is used.
-/
def Side (a b c d h : ℝ) : Prop :=
 (3*a ≤ 5*h ∨ a ≤ 5*c ∨ 6*a ≤ 5*(b+d)) ∧
 (a ≤ 2*b ∨ 2*(d-c) ≤ a ∨ 2*(a-b) ≤ d ∨ d ≤ 2*c) ∧
 (a ≤ 2*b ∨ b ≤ c ∨ b ≤ 2*d ∨ 3*b ≤ 2*h) ∧
 (a ≤ 2*b ∨ a ≤ h+c ∨ a ≤ 2*(d+c))

def Ok (a b c d h : ℝ) : Prop :=
 Side a b c d h ∧ Side b a d c h ∧ Side c d a b h ∧ Side d c b a h

set_option maxHeartbeats 5000000 in
theorem single (x y z w k p r : ℝ)
 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
 (hp : 0 ≤ p) (hr : k ≤ r) (hs : p ≤ r)
 (h : Ok x y z w k) : Ok (x+p) y z w r ∨ Ok x y (z+p) w r := by
 unfold Ok Side at *
 grind (splits := 1000)

set_option maxHeartbeats 5000000 in
theorem both (x y z w k p r : ℝ)
 (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
 (hp : 0 ≤ p) (hr : k ≤ r) (hs : p ≤ r)
 (h : Ok x y z w k) : Ok (x+p) (y+p) z w r ∨ Ok x y (z+p) (w+p) r := by
 unfold Ok Side at *
 grind (splits := 1000)

def Safe (s : State) := Ok s.x s.y s.z s.w s.k
def choose (s : State) (j : Job) : Bool := by
 classical
 exact if Safe (step s j true) then true else false

def Pos (s : State) := 0 ≤ s.x ∧ 0 ≤ s.y ∧ 0 ≤ s.z ∧ 0 ≤ s.w ∧ 0 ≤ s.k

lemma next (s : State) (j : Job) (hn : Pos s) (ho : Safe s) :
    Safe (step s j (choose s j)) := by
 have h : Safe (step s j true) ∨ Safe (step s j false) := by
  obtain ⟨x,y,z,w,k⟩ := s
  obtain ⟨p,hp,a,b⟩ := j
  obtain ⟨hx,hy,hz,hw,hk⟩ := hn
  change Ok x y z w k at ho
  cases a <;> cases b <;> simp [Safe,step]
  · exact ho
  · have t := single y x w z k p (max k p) hy hx hw hz hp (le_max_left _ _) (le_max_right _ _)
      ⟨ho.2.1,ho.1,ho.2.2.2,ho.2.2.1⟩
    rcases t with h|h
    · exact Or.inl ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
    · exact Or.inr ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
  · exact single x y z w k p (max k p) hx hy hz hw hp (le_max_left _ _) (le_max_right _ _) ho
  · exact both x y z w k p (max k p) hx hy hz hw hp (le_max_left _ _) (le_max_right _ _) ho
 unfold choose
 split
 · assumption
 · exact h.resolve_left (by assumption)

def Compare (s t : State) := Pos s ∧ Pos t ∧ s.x+s.z = t.x+t.z ∧
 s.y+s.w = t.y+t.w ∧ s.k ≤ span t

lemma advance (s t : State) (j : Job) (i b : Bool) (h : Compare s t) :
    Compare (step s j i) (step t j b) := by
 obtain ⟨p,hp,a,c⟩ := j
 simp only [Compare, Pos, span, le_max_iff] at h
 cases a <;> cases c <;> cases i <;> cases b <;>
   simp [Compare, Pos, step, span, le_max_iff, max_le_iff] <;> grind

lemma invariant {js t} (h : Offline js t) : Compare (run choose js) t ∧ Safe (run choose js) := by
 induction h with
 | init => simp [run,start,Compare,Pos,span,Safe,Ok,Side]
 | @snoc js t j b _ ih =>
   simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
   exact ⟨advance _ _ _ _ _ ih.1, next _ _ ih.1.1 ih.2⟩

lemma finish (s t : State) (hc : Compare s t) (hs : Safe s) :
    3 * span s ≤ 5 * span t := by
 have h1 : t.x ≤ span t := le_trans (le_max_left _ _) (le_max_left _ _)
 have h2 : t.y ≤ span t := le_trans (le_max_right _ _) (le_max_left _ _)
 have h3 : t.z ≤ span t := le_trans (le_max_left _ _) (le_max_right _ _)
 have h4 : t.w ≤ span t := le_trans (le_max_right _ _) (le_max_right _ _)
 obtain ⟨_,_,ha,hb,hk⟩ := hc
 obtain ⟨⟨hx,_⟩,⟨hy,_⟩,⟨hz,_⟩,⟨hw,_⟩⟩ := hs
 suffices span s ≤ 5 * span t / 3 by linarith
 change max (max s.x s.y) (max s.z s.w) ≤ _
 simp only [max_le_iff]
 refine ⟨⟨?_,?_⟩,?_,?_⟩
 · rcases hx with h|h|h <;> linarith
 · rcases hy with h|h|h <;> linarith
 · rcases hz with h|h|h <;> linarith
 · rcases hw with h|h|h <;> linarith

theorem upper : ∃ f : Policy, ∀ js t, Offline js t → 3 * span (run f js) ≤ 5 * span t := by
 refine ⟨choose, ?_⟩
 intro js t h
 exact finish _ _ (invariant h).1 (invariant h).2
lemma feasible (f : Policy) (js : List Job) : Offline js (run f js) := by
 rw [← List.reverse_reverse js]
 generalize js.reverse = xs
 induction xs with
 | nil => exact Offline.init
 | cons j js ih =>
   rw [List.reverse_cons]
   simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
   exact Offline.snoc _ _ ih
end
end Formalization44ErgenEsa25Makespa
