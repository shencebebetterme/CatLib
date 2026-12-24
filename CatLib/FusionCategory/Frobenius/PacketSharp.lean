/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:17:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketOrientedSteps

/-! # One-sided control at a pivot with at least three marks on the opposite side -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace Extremal

variable {S : Finset ℕ} {p q i j k x y : S} {A : Finset S}
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {M : S → End ℂ W} {I : Submodule ℂ W}

variable {E : S → Submodule ℂ W} {P Q : S → End ℂ W}

def back (r : ℕ) (M : S → End ℂ W) (j : S) := (M j)^(r-1)

structure Sharp (r : ℕ) (A : Finset S) (M : S → End ℂ W) (I : Submodule ℂ W) : Prop where
  thin : Thin A (motionRange M) I
  steps : Steps M (back r M) (motionRange M)
  chain : ∀ j ∈ A, 1 ≤ finrank ℂ (chainValues M A A [j])

variable {r : ℕ} (h : Sharp r A M I)
include h

theorem Sharp.tight {J : Finset S} (sub : J ⊆ A) (many : 3 ≤ J.card) :
    intervalValues M A J ≤ I := by
  have card := h.thin.large
  have le : I ≤ commonOn M J :=
    le_iInf fun a => le_iInf fun ha => h.thin.common a (sub ha)
  refine (interval_common (by omega : 2 ≤ A.card)).trans
    (Submodule.eq_of_le_of_finrank_le le ?_).ge
  rw [h.thin.line]
  have sum := Finset.sum_le_sum h.thin.rank
  rw [Finset.sum_const,smul_eq_mul] at sum
  refine partial_intersection_bound sub (Finset.card_pos.mp (by omega)) (motionRange M)
    I _ h.thin.common (fun j hj => iInf_le_of_le j (iInf_le_of_le hj le_rfl))
    h.thin.total h.thin.line.ge ?_
  rw [h.thin.dim]
  omega

theorem Sharp.earlier (hi : i ∈ A) (hj : j ∈ A) (ij : i ≤ j) (enough : ¬ right A j) :
    ∀ v ∈ I, M j v ∈ motionRange M i := by
  have card := h.thin.large
  have sub : chainValues M A A [j] ≤ I.map (M j) := by
    rw [chainValues,chainValues]
    unfold right at enough
    exact inf_le_right.trans (Submodule.map_mono (h.tight (Finset.filter_subset _ _) (by omega)))
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    rw [h.steps.dimMap,h.thin.line]
    exact h.chain j hj)
  intro v hv
  have t := eq.ge (show M j v ∈ I.map (M j) from ⟨v,hv,rfl⟩)
  rw [chainValues] at t
  exact interval_range (J := A.filter (· ≤ j)) (by omega : 2 ≤ A.card)
    (Finset.mem_filter.mpr ⟨hi,ij⟩) t.1

theorem Sharp.later (hi : i ∈ A) (hj : j ∈ A) (ji : j ≤ i) (enough : ¬ left A j) :
    ∀ v ∈ I, back r M j v ∈ motionRange M i := by
  have card := h.thin.large
  have sub : chainValues M A A [j] ≤ I := by
    rw [chainValues]
    unfold left at enough
    exact inf_le_left.trans (h.tight (Finset.filter_subset _ _) (by omega))
  have eq := Submodule.eq_of_le_of_finrank_le sub (h.thin.line.le.trans (h.chain j hj))
  intro v hv
  have t := eq.ge hv
  rw [chainValues,chainValues] at t
  obtain ⟨z,hz,rfl⟩ := t.2
  rw [h.steps.qp]
  exact interval_range (J := A.filter (j ≤ ·)) (by omega : 2 ≤ A.card)
    (Finset.mem_filter.mpr ⟨hi,ji⟩) hz

theorem Sharp.middle (hj : j ∈ core A) : Keeps (M j) I := by
  obtain ⟨mem,l,r'⟩ := core_mem.mp hj
  have sub : chainValues M A A [j] ≤ I ⊓ I.map (M j) := by
    rw [chainValues,chainValues]
    unfold left at l
    unfold right at r'
    exact inf_le_inf (h.tight (Finset.filter_subset _ _) (by omega))
      (Submodule.map_mono (h.tight (Finset.filter_subset _ _) (by omega)))
  have eq := Submodule.eq_of_le_of_finrank_le (sub.trans inf_le_right) (by
    rw [h.steps.dimMap,h.thin.line]
    exact h.chain j mem)
  exact fun v hv => (sub (eq.ge (show M j v ∈ I.map (M j) from ⟨v,hv,rfl⟩))).1

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest
