/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:38:50 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger
public import Mathlib.Analysis.CStarAlgebra.Classes

/-! # Endomorphism C*-algebras

For each object `X` of a C*-category the ring `End(X)` is a complex
C*-algebra. Its involution is the categorical dagger and its norm is the
Banach norm on `Hom(X,X)`. Composition in the endomorphism ring is
`(a * b).asHom = b.asHom ≫ a.asHom`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C] (X : C)

/-- The C*-norm and dagger on endomorphisms give `‖a⋆a‖ = ‖a‖²`. -/
@[instance_reducible] def endAlgebra : CStarAlgebra (End X) := by
  letI := homNormedAddCommGroup X X
  letI := homNormedSpace X X
  let e : End X ≃ₗ[ℂ] (X ⟶ X) := End.linearEquiv
  letI : Norm (End X) := ⟨fun a => ‖e a‖⟩
  let core : NormedSpace.Core ℂ (End X) := {
    norm_nonneg a := norm_nonneg (e a)
    norm_smul r a := by change ‖e (r • a)‖ = _; rw [map_smul, norm_smul]; rfl
    norm_triangle a b := by change ‖e (a + b)‖ ≤ _; rw [map_add]; exact norm_add_le _ _
    norm_eq_zero_iff a := (norm_eq_zero (a := e a)).trans e.map_eq_zero_iff }
  letI := NormedAddCommGroup.ofCore core
  letI := NormedSpace.ofCore core
  letI : NormedRing (End X) := {
    dist_eq := dist_eq_norm_neg_add
    norm_mul_le a b := (norm_comp_le b.asHom a.asHom).trans_eq (mul_comm _ _) }
  letI : StarRing (End X) := {
    star a := ⟨dagger a.asHom⟩
    star_involutive a := End.ext (DaggerCategory.dagger_dagger a.asHom)
    star_add a b := End.ext (dagger_add _ _)
    star_mul a b := End.ext (DaggerCategory.dagger_comp _ _) }
  letI : CompleteSpace (X ⟶ X) := complete X X
  let i : End X ≃ₗᵢ[ℂ] (X ⟶ X) := ⟨e, fun _ => rfl⟩
  exact {
    toCompleteSpace := i.toIsometryEquiv.completeSpace_iff.mpr inferInstance
    norm_smul_le r a := (norm_smul r a).le
    star_smul r a := End.ext (dagger_smul r a.asHom)
    norm_mul_self_le a := by
      change norm a.asHom * norm a.asHom ≤ norm (a.asHom ≫ dagger a.asHom)
      simpa only [sq] using (norm_comp_dagger a.asHom).symm.le }

end CatLib.CStarCategory
