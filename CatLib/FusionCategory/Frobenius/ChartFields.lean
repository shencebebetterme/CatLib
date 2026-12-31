/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:14:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitPowers
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Deck groups on a normal chart in an algebraic closure -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {F L : IntermediateField k K} {D : Subring K} {x : K}

def action (F : IntermediateField k K) : Gal(K/F) →* RingAut K :=
  MulSemiringAction.toRingAut _ _

theorem fixes (h : x ∈ F) : x ∈ invariants (action F) :=
  fun g => g.commutes (⟨x,h⟩ : F)

variable [Algebra F L] [IsScalarTower F L K]

theorem layer_sub : F ≤ L := by
  intro a ha
  have h := IsScalarTower.algebraMap_apply F L K (⟨a,ha⟩ : F)
  change a = (algebraMap F L (⟨a,ha⟩ : F)).val at h
  exact h.symm ▸ (algebraMap F L (⟨a,ha⟩ : F)).2

variable [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] in
theorem layer_stable (g : Gal(K/F)) (m : x ∈ L) : g x ∈ L := by
  let y : L := ⟨x,m⟩
  have h : (g.restrictNormal L y).val = g x := g.restrictNormal_commutes L y
  exact h ▸ (g.restrictNormal L y).2

omit [FiniteDimensional F L] in
theorem chart_stable (sub : D ≤ F.toSubring) : Stable (action F) (normRing D L) := by
  intro g x m
  let l : K →ₐ[D] K := { g.toRingHom with commutes' := fun a => fixes (sub a.2) g }
  exact ⟨layer_stable g m.1,(show IsIntegral D x from m.2).map l⟩

theorem chart_finite (h : Stable (action F) (normRing D L)) : Finite h.action.range := by
  let φ := AlgEquiv.restrictNormalHom (F := F) (K₁ := K) L
  have le : φ.ker ≤ h.action.rangeRestrict.ker := by
    intro g hg
    apply Subtype.ext
    change h.action g = 1
    rw [← map_one h.action,h.eq_iff]
    intro x m
    let y : L := ⟨x,m.1⟩
    have e : algebraMap L K (φ g y) = g x := g.restrictNormal_commutes L y
    rw [show φ g = 1 from hg] at e
    exact e.symm
  let ψ := φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective
    ⟨h.action.rangeRestrict,by simpa using le⟩
  apply Finite.of_surjective ψ
  intro y
  obtain ⟨g,rfl⟩ := h.action.rangeRestrict_surjective y
  exact ⟨φ.rangeRestrict g,by simp [ψ]⟩

variable [IsAlgClosed K] [Algebra.IsAlgebraic F K]

theorem layer_fixed (m : x ∈ L) (h : x ∈ invariants (action F)) : x ∈ F := by
  let y : L := ⟨x,m⟩
  have : IsAlgClosure F K := ⟨inferInstance,inferInstance⟩
  have fix : ∀ g : Gal(L/F), g y = y := by
    intro g
    obtain ⟨a,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) K g
    exact Subtype.ext ((a.restrictNormal_commutes L y).trans (h a))
  obtain ⟨v,hv⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y).mpr fix
  have e : v.val = x := (IsScalarTower.algebraMap_apply F L K v).trans (congrArg Subtype.val hv)
  exact e ▸ v.2

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
