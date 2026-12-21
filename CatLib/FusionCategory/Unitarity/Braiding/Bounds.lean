/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:58:22 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.DirectSum
public import CatLib.TensorCategory.Unitary.SimpleStandardSolution
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Order bounds in a unitary fusion category -/
@[expose] public section
noncomputable section
open CategoryTheory Category MonoidalCategory
namespace CatLib.Unitary
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

variable {X Y : C}

theorem order_bound {f : X ⟶ X} (P : Positive f) (M : ℝ) (m : 0 ≤ M) :
    norm f ≤ M ↔ Positive ((M : ℂ) • 𝟙 X - f) := by
  let := endAlgebra X
  let := CStarAlgebra.spectralOrder (End X)
  let := CStarAlgebra.spectralOrderedRing (End X)
  have h : 0 ≤ End.of f := by
    obtain ⟨a,rfl⟩ := P
    exact star_mul_self_nonneg (End.of a)
  have e : algebraMap ℝ (End X) M = End.of ((M : ℂ) • 𝟙 X) := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (End X)]
    rfl
  change ‖End.of f‖ ≤ M ↔ _
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ m h,e,← sub_nonneg,
    CStarAlgebra.nonneg_iff_eq_star_mul_self]
  constructor
  · rintro ⟨a,r⟩
    exact ⟨a.asHom,congrArg End.asHom r⟩
  · rintro ⟨a,r⟩
    exact ⟨End.of a,End.ext r⟩

theorem simple_square [Simple X] (f : X ⟶ Y) :
    ∃ a : ℝ, 0 ≤ a ∧ f ≫ dagger f = (a : ℂ) • 𝟙 X := by
  obtain ⟨g,h⟩ := comp_dagger_positive f
  obtain ⟨z,rfl⟩ := endomorphism_simple_eq_smul_id ℂ g
  refine ⟨Complex.normSq z,Complex.normSq_nonneg _,?_⟩
  rw [h,dagger_smul,DaggerCategory.dagger_id,Linear.smul_comp,
    Linear.comp_smul,id_comp,smul_smul]
  exact congrArg (fun z : ℂ => z • 𝟙 X) (Complex.mul_conj z)

theorem positive_whisker {p : X ⟶ X} (P : Positive p) (Y : C) : Positive (p ▷ Y) := by
  obtain ⟨f,rfl⟩ := P
  rw [comp_whiskerRight,← dagger_whiskerRight]
  exact positive_square _

end CatLib.Unitary
