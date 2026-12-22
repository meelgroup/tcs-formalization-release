import Formalization70KaplanEsa26Cataly.Model.Run

/-!
# Frame lemmas for the register machine

Program-independent facts about `Machine.exec`, each proved once by induction on the
statement:

* `exec_touched` — the registers touched by an execution are among those touched
  before and those the program text names (`Stmt.regs`).
* `exec_dreg_frame`, `exec_ireg_frame` — a regular register that the program text
  never writes keeps its value.
* `exec_passes_of_noPass`, `exec_cat_of_noCatWrite` — a text with no pass starts no
  pass; a text with no catalytic write leaves the catalytic memory alone.
* `loopRun_inv` — the Hoare rule for counted loops.

`wData`, `wIdx`, `wCat` and `hasPass` are syntactic write sets, defined here on the
proof side.
-/

set_option autoImplicit false

namespace Formalization70KaplanEsa26Cataly.Analysis.MachineProof

open Formalization70KaplanEsa26Cataly.Machine

variable {n k q : ℕ}

/-! ## Syntactic write sets -/

/-- Data registers an instruction writes. -/
def wDataI : Instr → Finset ℕ
  | .setZero d => {d}
  | .setOne d => {d}
  | .mulCat d _ _ => {d}
  | .mulCoef d _ => {d}
  | .addReg d _ => {d}
  | .subReg d _ => {d}
  | _ => ∅

/-- Does an instruction write catalytic memory? -/
def wCatI : Instr → Bool
  | .catAdd .. => true
  | .catSub .. => true
  | .streamAdd _ => true
  | _ => false

/-- Data registers a statement may write. -/
def wData : Stmt → Finset ℕ
  | .skip => ∅
  | .instr i => wDataI i
  | .seq a b => wData a ∪ wData b
  | .loop _ _ _ body => wData body
  | .pass body => wData body

/-- Index registers a statement may write (only loop counters are written). -/
def wIdx : Stmt → Finset ℕ
  | .skip => ∅
  | .instr _ => ∅
  | .seq a b => wIdx a ∪ wIdx b
  | .loop c _ _ body => insert c (wIdx body)
  | .pass body => wIdx body

/-- Does a statement write catalytic memory? -/
def wCat : Stmt → Bool
  | .skip => false
  | .instr i => wCatI i
  | .seq a b => wCat a || wCat b
  | .loop _ _ _ body => wCat body
  | .pass body => wCat body

/-- Does a statement contain a pass? -/
def hasPass : Stmt → Bool
  | .skip => false
  | .instr _ => false
  | .seq a b => hasPass a || hasPass b
  | .loop _ _ _ body => hasPass body
  | .pass _ => true

/-! ## Unfolding lemmas -/

@[simp] theorem setIdx_cat (c v : ℕ) (s : MState n k q) : (setIdx c v s).cat = s.cat := rfl
@[simp] theorem setIdx_dreg (c v : ℕ) (s : MState n k q) : (setIdx c v s).dreg = s.dreg := rfl
@[simp] theorem setIdx_ireg (c v : ℕ) (s : MState n k q) :
    (setIdx c v s).ireg = Function.update s.ireg c v := rfl
@[simp] theorem setIdx_passes (c v : ℕ) (s : MState n k q) :
    (setIdx c v s).passes = s.passes := rfl
@[simp] theorem setIdx_touched (c v : ℕ) (s : MState n k q) :
    (setIdx c v s).touched = insert (.idx c) s.touched := rfl
@[simp] theorem setIdx_fault (c v : ℕ) (s : MState n k q) : (setIdx c v s).fault = s.fault := rfl
@[simp] theorem setIdx_maxIdx (c v : ℕ) (s : MState n k q) :
    (setIdx c v s).maxIdx = max s.maxIdx v := rfl

theorem exec_skip (σ : List (Fin n)) (tape : List (ZMod q)) (cur : ℕ) (s : MState n k q) :
    exec σ tape cur .skip s = s := rfl

theorem exec_instr (σ : List (Fin n)) (tape : List (ZMod q)) (cur : ℕ) (i : Instr)
    (s : MState n k q) : exec σ tape cur (.instr i) s = step tape cur i s := rfl

theorem exec_seq (σ : List (Fin n)) (tape : List (ZMod q)) (cur : ℕ) (a b : Stmt)
    (s : MState n k q) : exec σ tape cur (.seq a b) s = exec σ tape cur b (exec σ tape cur a s) :=
  rfl

theorem exec_loop (σ : List (Fin n)) (tape : List (ZMod q)) (cur c : ℕ) (lo hi : IExp)
    (body : Stmt) (s : MState n k q) :
    exec σ tape cur (.loop c lo hi body) s =
      loopRun c (hi.eval n k s.ireg) (exec σ tape cur body) (hi.eval n k s.ireg)
        (setIdx c (lo.eval n k s.ireg) { s with touched := s.touched ∪ lo.regs ∪ hi.regs }) :=
  rfl

/-- The state in which a loop's first comparison happens: the counter holds `lo`. -/
def loopStart (n k : ℕ) {q : ℕ} (c : ℕ) (lo hi : IExp) (s : MState n k q) : MState n k q :=
  setIdx c (lo.eval n k s.ireg) { s with touched := s.touched ∪ lo.regs ∪ hi.regs }

@[simp] theorem loopStart_cat (c : ℕ) (lo hi : IExp) (s : MState n k q) :
    (loopStart n k c lo hi s).cat = s.cat := rfl
@[simp] theorem loopStart_dreg (c : ℕ) (lo hi : IExp) (s : MState n k q) :
    (loopStart n k c lo hi s).dreg = s.dreg := rfl
@[simp] theorem loopStart_ireg (c : ℕ) (lo hi : IExp) (s : MState n k q) :
    (loopStart n k c lo hi s).ireg = Function.update s.ireg c (lo.eval n k s.ireg) := rfl
@[simp] theorem loopStart_fault (c : ℕ) (lo hi : IExp) (s : MState n k q) :
    (loopStart n k c lo hi s).fault = s.fault := rfl
@[simp] theorem loopStart_maxIdx (c : ℕ) (lo hi : IExp) (s : MState n k q) :
    (loopStart n k c lo hi s).maxIdx = max s.maxIdx (lo.eval n k s.ireg) := rfl

theorem exec_loop' (σ : List (Fin n)) (tape : List (ZMod q)) (cur c : ℕ) (lo hi : IExp)
    (body : Stmt) (s : MState n k q) :
    exec σ tape cur (.loop c lo hi body) s =
      loopRun c (hi.eval n k s.ireg) (exec σ tape cur body) (hi.eval n k s.ireg)
        (loopStart n k c lo hi s) := rfl

theorem exec_pass (σ : List (Fin n)) (tape : List (ZMod q)) (cur : ℕ) (body : Stmt)
    (s : MState n k q) :
    exec σ tape cur (.pass body) s =
      σ.foldl (fun s x => exec σ tape x.val body s) { s with passes := s.passes + 1 } := rfl

theorem loopRun_zero (c B : ℕ) (body : MState n k q → MState n k q) (s : MState n k q) :
    loopRun c B body 0 s = s := rfl

theorem loopRun_succ (c B f : ℕ) (body : MState n k q → MState n k q) (s : MState n k q) :
    loopRun c B body (f + 1) s =
      if s.ireg c < B then loopRun c B body f (setIdx c ((body s).ireg c + 1) (body s))
      else s := rfl

@[simp] theorem step_ireg (tape : List (ZMod q)) (cur : ℕ) (ins : Instr) (s : MState n k q) :
    (step tape cur ins s).ireg = s.ireg := by cases ins <;> rfl

@[simp] theorem step_passes (tape : List (ZMod q)) (cur : ℕ) (ins : Instr) (s : MState n k q) :
    (step tape cur ins s).passes = s.passes := by cases ins <;> rfl

@[simp] theorem step_maxIdx (tape : List (ZMod q)) (cur : ℕ) (ins : Instr) (s : MState n k q) :
    (step tape cur ins s).maxIdx = s.maxIdx := by cases ins <;> rfl

@[simp] theorem step_touched (tape : List (ZMod q)) (cur : ℕ) (ins : Instr) (s : MState n k q) :
    (step tape cur ins s).touched = s.touched ∪ ins.regs := by cases ins <;> rfl

theorem step_dreg_frame (tape : List (ZMod q)) (cur : ℕ) (ins : Instr) (s : MState n k q)
    (a : ℕ) (ha : a ∉ wDataI ins) : (step tape cur ins s).dreg a = s.dreg a := by
  cases ins <;> simp_all [step, wDataI, Function.update_of_ne]

theorem step_cat_frame (tape : List (ZMod q)) (cur : ℕ) (ins : Instr) (s : MState n k q)
    (h : wCatI ins = false) : (step tape cur ins s).cat = s.cat := by
  cases ins <;> simp_all [step, wCatI]

/-! ## Generic preservation -/

/-- A property preserved by the body and by every counter write is preserved by the
loop. -/
theorem loopRun_preserve (P : MState n k q → Prop) (c B : ℕ)
    (body : MState n k q → MState n k q) (hb : ∀ t, P t → P (body t))
    (hs : ∀ t v, P t → P (setIdx c v t)) :
    ∀ (f : ℕ) (t : MState n k q), P t → P (loopRun c B body f t) := by
  intro f
  induction f with
  | zero => intro t ht; exact ht
  | succ f ih =>
    intro t ht
    rw [loopRun_succ]
    split_ifs
    · exact ih _ (hs _ _ (hb _ ht))
    · exact ht

theorem foldl_preserve {α : Type} (P : MState n k q → Prop) (g : MState n k q → α → MState n k q)
    (hg : ∀ t x, P t → P (g t x)) : ∀ (l : List α) (t : MState n k q), P t → P (l.foldl g t) := by
  intro l
  induction l with
  | nil => intro t ht; exact ht
  | cons x l ih => intro t ht; exact ih _ (hg _ _ ht)

/-- **Hoare rule for counted loops.** If every iteration at counter value `v < B` keeps
the counter at `v` and moves the invariant from `v` to `v + 1` (after the increment),
then the loop started at `v ≤ B` with enough fuel ends in the invariant at `B`. -/
theorem loopRun_inv (c B : ℕ) (body : MState n k q → MState n k q)
    (Inv : ℕ → MState n k q → Prop)
    (hstep : ∀ v t, v < B → t.ireg c = v → Inv v t →
      (body t).ireg c = v ∧ Inv (v + 1) (setIdx c (v + 1) (body t))) :
    ∀ (f v : ℕ) (t : MState n k q), t.ireg c = v → v ≤ B → B - v ≤ f → Inv v t →
      Inv B (loopRun c B body f t) := by
  intro f
  induction f with
  | zero =>
    intro v t _ hvB hf hI
    have : v = B := by omega
    subst this; exact hI
  | succ f ih =>
    intro v t hc hvB hf hI
    rw [loopRun_succ]
    by_cases hlt : t.ireg c < B
    · simp only [hlt, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hstep v t (hc ▸ hlt) hc hI
      rw [h1]
      exact ih (v + 1) _ (by simp) (by omega) (by omega) h2
    · simp only [hlt, ↓reduceIte]
      have : v = B := by omega
      subst this; exact hI

/-! ## Frame theorems -/

/-- The registers touched during an execution are among those touched before and those
the program text names. -/
theorem exec_touched (σ : List (Fin n)) (tape : List (ZMod q)) (p : Stmt) :
    ∀ (cur : ℕ) (s : MState n k q) (X : Finset Reg), p.regs ⊆ X → s.touched ⊆ X →
      (exec σ tape cur p s).touched ⊆ X := by
  induction p with
  | skip => intro cur s X _ hs; exact hs
  | instr i =>
    intro cur s X hp hs
    rw [exec_instr, step_touched]
    exact Finset.union_subset hs hp
  | seq a b iha ihb =>
    intro cur s X hp hs
    simp only [Stmt.regs, Finset.union_subset_iff] at hp
    exact ihb cur _ X hp.2 (iha cur s X hp.1 hs)
  | loop c lo hi body ih =>
    intro cur s X hp hs
    simp only [Stmt.regs, Finset.union_subset_iff, Finset.singleton_subset_iff] at hp
    obtain ⟨⟨⟨hc, hlo⟩, hhi⟩, hbody⟩ := hp
    rw [exec_loop]
    refine loopRun_preserve (fun t => t.touched ⊆ X) _ _ _ (fun t ht => ih cur t X hbody ht)
      (fun t v ht => ?_) _ _ ?_
    · simp only [setIdx_touched]; exact Finset.insert_subset hc ht
    · simp only [setIdx_touched]
      exact Finset.insert_subset hc
        (Finset.union_subset (Finset.union_subset hs hlo) hhi)
  | pass body ih =>
    intro cur s X hp hs
    rw [exec_pass]
    exact foldl_preserve (fun t => t.touched ⊆ X) _ (fun t x ht => ih x.val t X hp ht) _ _ hs

/-- A data register that the program text never writes keeps its value. -/
theorem exec_dreg_frame (σ : List (Fin n)) (tape : List (ZMod q)) (a : ℕ) (p : Stmt) :
    a ∉ wData p → ∀ (cur : ℕ) (s : MState n k q), (exec σ tape cur p s).dreg a = s.dreg a := by
  induction p with
  | skip => intro _ cur s; rfl
  | instr i => intro ha cur s; exact step_dreg_frame tape cur i s a ha
  | seq x y ihx ihy =>
    intro ha cur s
    simp only [wData, Finset.mem_union, not_or] at ha
    rw [exec_seq, ihy ha.2, ihx ha.1]
  | loop c lo hi body ih =>
    intro ha cur s
    rw [exec_loop]
    exact loopRun_preserve (fun t => t.dreg a = s.dreg a) _ _ _
      (fun t ht => (ih ha cur t).trans ht) (fun t v ht => ht) _ _ rfl
  | pass body ih =>
    intro ha cur s
    rw [exec_pass]
    exact foldl_preserve (fun t => t.dreg a = s.dreg a) _
      (fun t x ht => (ih ha x.val t).trans ht) _ _ rfl

/-- An index register that the program text never writes keeps its value. -/
theorem exec_ireg_frame (σ : List (Fin n)) (tape : List (ZMod q)) (a : ℕ) (p : Stmt) :
    a ∉ wIdx p → ∀ (cur : ℕ) (s : MState n k q), (exec σ tape cur p s).ireg a = s.ireg a := by
  induction p with
  | skip => intro _ cur s; rfl
  | instr i => intro _ cur s; exact congrFun (step_ireg tape cur i s) a
  | seq x y ihx ihy =>
    intro ha cur s
    simp only [wIdx, Finset.mem_union, not_or] at ha
    rw [exec_seq, ihy ha.2, ihx ha.1]
  | loop c lo hi body ih =>
    intro ha cur s
    simp only [wIdx, Finset.mem_insert, not_or] at ha
    rw [exec_loop]
    refine loopRun_preserve (fun t => t.ireg a = s.ireg a) _ _ _
      (fun t ht => (ih ha.2 cur t).trans ht) (fun t v ht => ?_) _ _ ?_
    · simp only [setIdx_ireg]; rw [Function.update_of_ne ha.1]; exact ht
    · simp only [setIdx_ireg]; rw [Function.update_of_ne ha.1]
  | pass body ih =>
    intro ha cur s
    rw [exec_pass]
    exact foldl_preserve (fun t => t.ireg a = s.ireg a) _
      (fun t x ht => (ih ha x.val t).trans ht) _ _ rfl

/-- A program text without a pass starts no pass. -/
theorem exec_passes_of_noPass (σ : List (Fin n)) (tape : List (ZMod q)) (p : Stmt) :
    hasPass p = false → ∀ (cur : ℕ) (s : MState n k q),
      (exec σ tape cur p s).passes = s.passes := by
  induction p with
  | skip => intro _ cur s; rfl
  | instr i => intro _ cur s; exact step_passes tape cur i s
  | seq x y ihx ihy =>
    intro h cur s
    simp only [hasPass, Bool.or_eq_false_iff] at h
    rw [exec_seq, ihy h.2, ihx h.1]
  | loop c lo hi body ih =>
    intro h cur s
    rw [exec_loop]
    exact loopRun_preserve (fun t => t.passes = s.passes) _ _ _
      (fun t ht => (ih h cur t).trans ht) (fun t v ht => ht) _ _ rfl
  | pass body _ => intro h; simp [hasPass] at h

/-- A program text without a catalytic write leaves the catalytic memory alone. -/
theorem exec_cat_of_noCatWrite (σ : List (Fin n)) (tape : List (ZMod q)) (p : Stmt) :
    wCat p = false → ∀ (cur : ℕ) (s : MState n k q), (exec σ tape cur p s).cat = s.cat := by
  induction p with
  | skip => intro _ cur s; rfl
  | instr i => intro h cur s; exact step_cat_frame tape cur i s h
  | seq x y ihx ihy =>
    intro h cur s
    simp only [wCat, Bool.or_eq_false_iff] at h
    rw [exec_seq, ihy h.2, ihx h.1]
  | loop c lo hi body ih =>
    intro h cur s
    rw [exec_loop]
    exact loopRun_preserve (fun t => t.cat = s.cat) _ _ _
      (fun t ht => (ih h cur t).trans ht) (fun t v ht => ht) _ _ rfl
  | pass body ih =>
    intro h cur s
    rw [exec_pass]
    exact foldl_preserve (fun t => t.cat = s.cat) _
      (fun t x ht => (ih h x.val t).trans ht) _ _ rfl

end Formalization70KaplanEsa26Cataly.Analysis.MachineProof
