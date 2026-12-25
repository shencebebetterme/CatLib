/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:53:00 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.FlatDetection
public import CatLib.CategoryTheory.Linear.ModuleObjects.Projective

/-! # Exactly when degree one base change holds for all finite projective algebras
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable (k : Type u) [CommRing k]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

variable (F : C ⥤ D) [F.Additive] [F.Linear k] [HasFiniteBiproducts C] [HasCokernels C]

theorem surjective_criterion (K : Type*) [Ring K] [Algebra k K] [Module.Finite k K]
    [Module.Projective k K] :
    Function.Surjective (baseChange k K F) ↔ Function.Surjective (fromCenter k K (End F)) := by
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h (centralizerEquiv k K F x)
    exact ⟨y, (centralizerEquiv k K F).injective ((centralizerEquiv_apply k K F y).trans hy)⟩
  · intro h x
    obtain ⟨y, hy⟩ := h ((centralizerEquiv k K F).symm x)
    exact ⟨y, by rw [← centralizerEquiv_apply, hy, AlgEquiv.apply_symm_apply]⟩

/-- Surjectivity over all finite free algebras is already enough to force
flatness of the endomorphism algebra. -/
theorem flat_iff_surjective :
    Module.Flat k (End F) ↔ ∀ (K : Type u) [Ring K] [Algebra k K]
      [Module.Finite k K] [Module.Free k K], Function.Surjective (baseChange k K F) := by
  rw [flat_iff_finite_free]
  exact ⟨fun h K _ _ _ _ => (surjective_criterion k F K).mpr (h K),
    fun h K _ _ _ _ => (surjective_criterion k F K).mp (h K)⟩

/-- The exact obstruction in degree one to uniform finite projective base change.
One may test in the universe of the ground ring. The forward implication
holds for coefficient algebras of any size. -/
theorem flat_iff_baseChange :
    Module.Flat k (End F) ↔ ∀ (K : Type u) [Ring K] [Algebra k K]
      [Module.Finite k K] [Module.Projective k K], Function.Bijective (baseChange k K F) := by
  rw [flat_iff_projective]
  exact ⟨fun h K _ _ _ _ => (centralizer_criterion k K F).mpr (h K),
    fun h K _ _ _ _ => (centralizer_criterion k K F).mp (h K)⟩

end CatLib.ModuleObjects
