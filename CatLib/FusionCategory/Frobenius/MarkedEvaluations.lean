/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:16:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SeparatingCoordinate
public import CatLib.FusionCategory.Frobenius.EvaluationEquations

/-! # Power equations on evaluations of functions with bounded poles -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K E B W : Type} [Field K] [Field E] [Algebra K E] {p n : ℕ}
    {x : E} {b : B → K} {I : Type}
    {M : Marked E W p n x b} {a : I → K}

/-- Residue maps on the functions regular outside the marked fibers. -/
structure Samples (M : Marked E W p n x b) (a : I → K) where
  ev : E → I → K
  zero : ev 0 = 0
  add : ∀ f ∈ M.level n, ∀ g ∈ M.level n, ev (f+g) = ev f + ev g
  smul : ∀ c : K, ∀ f ∈ M.level n, ev (c • f) = c • ev f
  expansion : ∀ (h : ℕ) (f : Fin p → E), (∀ j, f j ∈ M.level h) →
    ∀ (c : K) (i : I), ev (expand (shift x c) f) i =
      ∑ j : Fin p, (a i - c)^(j : ℕ) * (ev (f j) i)^p

namespace Samples
variable (S : Samples M a)

def values (d : Table B n) : Submodule K (I → K) where
  carrier := S.ev '' (M.space d : Set E)
  zero_mem' := ⟨0,(M.space d).zero_mem,S.zero⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,(M.space d).add_mem hf hg,S.add _ (M.le_level d hf) _ (M.le_level d hg)⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl⟩
    exact ⟨_,(M.space d).smul_mem c hf,S.smul c _ (M.le_level d hf)⟩

theorem mem {d : Table B n} {v : I → K} :
    v ∈ S.values d ↔ ∃ f ∈ M.space d, S.ev f = v := Iff.rfl

theorem max_mem {v : I → K} :
    v ∈ S.values (maxTable B n) ↔ ∃ f ∈ M.level n, S.ev f = v := by
  rw [mem,M.max_eq]

variable [Fact p.Prime] [CharP K p] [CharP E p] [PerfectRing K p]

/-- For the reverse implication the reconstructions at all marks agree
as functions because their evaluations agree on a separating set. -/
theorem equations [Nonempty B]
    (ex : ∀ c : K, ∀ z : E, ∃ f : Fin p → E, expand (shift x c) f = z)
    (inj : Set.InjOn S.ev (M.level ((p+p)*n) : Set E)) :
    Equations p update (fun i l => a l - b i) S.values := by
  intro d v
  rw [S.mem]
  constructor
  · rintro ⟨z,m,rfl⟩ i
    obtain ⟨f,rfl⟩ := ex (b i) z
    have h := M.components m
    exact ⟨fun j => S.ev (f j),fun j => (S.mem).mpr ⟨_,h j,rfl⟩,
      S.expansion n f (fun j => M.le_level _ (h j)) _⟩
  intro y
  have obtain_lift (i : B) : ∃ z ∈ M.level ((p+p)*n), S.ev z = v ∧
      ∀ w, M.tag w = some i → (M.o w).AtLeast (-M.budget d w) z := by
    obtain ⟨u,h,e⟩ := y i
    choose f mf ef using fun j => S.mem.mp (h j)
    have l := fun j => M.le_level _ (mf j)
    refine ⟨_,M.expanded i l,?_,fun w z => M.selected mf z⟩
    ext r
    rw [S.expansion n f l,e r]
    simp only [ef]
  obtain ⟨z,m,h,_⟩ := obtain_lift (Classical.arbitrary B)
  refine ⟨z,M.mem_space.mpr fun w => ?_,h⟩
  cases e : M.tag w with
  | none =>
    rw [M.ordinary _ e]
    simpa only [Marked.budgetAt,e,↓reduceIte] using M.mem_level.mp m w
  | some i =>
    obtain ⟨z',m',h',s⟩ := obtain_lift i
    rw [inj m m' (h.trans h'.symm)]
    exact s w e

/-- If one lift acts correctly on a separating subset and the maximal
space descends, this lift has the prescribed residue action at every
sample. Higher pole bounds follow by induction, with no genus estimate. -/
theorem extend_action
    (ex : ∀ c : K, ∀ z : E, ∃ f : Fin p → E, expand (shift x c) f = z)
    (inf : ∃ j, b j = 0)
    {φ : K →+* K} (fixed : ∀ i, φ (a i) = a i)
    (keep : Preserves (S.values (maxTable B n)) φ)
    {σ : E →+* E} (fix : σ x = x)
    (stable : ∀ h, ∀ f ∈ M.level h, σ f ∈ M.level h)
    {s : Set I}
    (sep : ∀ f ∈ M.level n, ∀ g ∈ M.level n, (∀ i ∈ s, S.ev f i = S.ev g i) → f = g)
    (agree : ∀ f ∈ M.level n, ∀ i ∈ s, S.ev (σ f) i = φ (S.ev f i)) :
    ∀ h, ∀ f ∈ M.level h, ∀ i, S.ev (σ f) i = φ (S.ev f i) := by
  have low (f) (m : f ∈ M.level n) : ∀ i, S.ev (σ f) i = φ (S.ev f i) := by
    obtain ⟨g,hg,e⟩ := S.max_mem.mp (keep _ (S.max_mem.mpr ⟨f,m,rfl⟩))
    have eq := sep _ (stable n f m) _ hg fun i mi => (agree _ m i mi).trans (congrFun e i).symm
    rw [eq,e]
    exact fun _ => rfl
  obtain ⟨k,hk⟩ := inf
  intro h
  induction h with
  | zero => exact fun f m => low f (M.mono (Nat.zero_le _) m)
  | succ h ih =>
    rcases le_or_gt (h+1) n with e|e
    · exact fun f m => low f (M.mono e m)
    intro z m i
    obtain ⟨f,rfl⟩ := ex (b k) z
    have small := M.reduce_level k h (by omega) m
    have act : σ (expand (shift x (b k)) f) =
        expand (shift x (b k)) (fun j => σ (f j)) := by
      simp [expand,shift,hk,map_sum,fix]
    rw [act,S.expansion h _ (fun j => stable h _ (small j)),S.expansion h _ small,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih _ (small j),map_mul,map_pow,map_pow,map_sub,fixed,hk,map_zero]

end Samples

end CatLib.Frobenius.External.Companion.Evaluation
