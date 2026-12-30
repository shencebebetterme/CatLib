/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:33:23 +08:00
-/
module

public import CatLib.Modular.WZW.TiltingClosure
public import CatLib.Modular.WZW.AdjointProjection
public import CatLib.CategoryTheory.Linear.SurvivingIndecomposables

/-! # The dimension test for indecomposable summands of alcove tensor words

For the parameter of order `2 d (k + h∨)`, the alcove inequality for
a dominant highest weight is the bound by `k` on its comark sum.
The proof uses the unquotiented type-one category to distinguish
indecomposable objects from simples in the trace quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} {h : t.LongestAction k} {X : h.AlcoveTensors}

/-- An indecomposable in the level bound is already a single alcove module
in the original category. -/
theorem alcoveTensor_iso_of_bound (d : Indecomposable X.obj.obj.obj)
    (b : LevelBound X.obj.obj.obj) :
    ∃ a : Weight t k, Nonempty (X ≅ h.alcoveTensor a) := by
  have : FiniteDimensional ℂ (End X.obj.obj.obj) := End.linearEquiv.symm.finiteDimensional
  have : Simple X.obj.obj.obj :=
    (image_simple_or_zero ℂ (𝟭 _) d b.semisimple).resolve_right d.1
  obtain ⟨a,⟨e⟩⟩ := b.simple
  exact ⟨a,⟨h.alcoveClosure.isoMk
    (h.balancing.ribbonObjects.isoMk (h.cactus.good.isoMk e))⟩⟩

/-- The dimension criterion, without choosing a highest vector. -/
theorem alcoveTensor_dim_ne_zero_iff (d : Indecomposable X.obj.obj.obj) :
    (h.alcoveRibbon.trace (𝟙 X)).asHom ≠ 0 ↔ LevelBound X.obj.obj.obj := by
  have hc : h.SurvivingClosed := t.survivingClosed k
  rw [ne_eq, ← h.alcoveClosure.ι.map_eq_zero_iff]
  change h.ambientCyclicTrace.tr X.obj (𝟙 X.obj) ≠ 0 ↔ _
  rw [hc.survives_iff X.property (h.indecomposable_ambient d)]
  constructor
  · rintro ⟨a,⟨e⟩⟩
    exact a.val.levelBound.of_mono (h.cactus.good.ι.mapIso
      (h.balancing.ribbonObjects.ι.mapIso e)).hom
  · intro b
    obtain ⟨a,⟨e⟩⟩ := alcoveTensor_iso_of_bound d b
    exact ⟨⟨a,h.dimension_ne_zero a (t.characters a)⟩,⟨h.alcoveClosure.ι.mapIso e⟩⟩

/-- Outside the alcove the entire endomorphism algebra has zero trace. -/
theorem alcoveTensor_negligible_iff (d : Indecomposable X.obj.obj.obj) :
    NegligibleObject h.alcoveRibbon X ↔ ¬ LevelBound X.obj.obj.obj := by
  rw [← alcoveTensor_dim_ne_zero_iff d, not_not]
  refine ⟨fun hz => hz (𝟙 X), fun hz f => ?_⟩
  have := h.ambientTensorCategory
  obtain ⟨a,ha⟩ := h.ambientCyclicTrace.trace_eq_smul_id
    (LocallyFinite.finite_length ℂ X.obj) (h.indecomposable_ambient d) f.hom
  have z : h.ambientCyclicTrace.tr X.obj (𝟙 X.obj) = 0 :=
    h.alcoveClosure.ι.map_eq_zero_iff.mpr hz
  apply h.alcoveClosure.ι.map_eq_zero_iff.mp
  change h.ambientCyclicTrace.tr X.obj f.hom = 0
  rw [ha,z,smul_zero]

/-- A highest weight lies in the alcove precisely when the indecomposable
has nonzero dimension. Only maximality of its level among the weights is
needed, so the statement also applies to any extremal vector of that level. -/
theorem alcoveTensor_dim_ne_zero_iff_level (d : Indecomposable X.obj.obj.obj)
    (a : Fin t.rank → ℕ) {v : X.obj.obj.obj.obj.obj.V}
    (hv : X.obj.obj.obj.obj.p.proj (fun i => (a i : ℤ)) v = v) (hne : v ≠ 0)
    (htop : ∀ i, t.signedLevel (X.obj.obj.obj.obj.p.degree i) ≤ (t.level a : ℤ)) :
    (h.alcoveRibbon.trace (𝟙 X)).asHom ≠ 0 ↔ t.level a ≤ k := by
  rw [alcoveTensor_dim_ne_zero_iff d]
  refine ⟨fun hb => ?_, fun ha i => (htop i).trans (Int.ofNat_le.mpr ha)⟩
  have e := hb.of_proj hv hne
  rw [t.signedLevel_cast] at e
  exact Int.ofNat_le.mp e

end CatLib.WZW.DynkinType.LongestAction
