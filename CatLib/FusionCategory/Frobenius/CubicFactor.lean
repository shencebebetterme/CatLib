/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:26:34 +08:00
-/
module

public import CatLib.Models.EvenSU2Five.Fusion
public import CatLib.FusionCategory.Frobenius.CubicMotion
public import CatLib.Classification.RankThree.SphericalCover.SignedDescent
public import CatLib.FusionCategory.Frobenius.Statements

/-! # A self-dual simple with a three-cycle on its squared norm

Use the realized even SU(2) level-five table. The computation works
with any spherical structure on any realization of this table.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
open RankThree

theorem cubic_factor {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (e : Fin 3 ≃ SimpleClass C)
    (table : categoryTable ℂ e = selfDualTable 1 1 1 0)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    Nonempty ((e 2).rep ≅ (e 2).repᘁ) ∧ DyadicMotion (squaredNormOfIso ℂ (s (e 2))) ∧
    ∃ b : ℂ, IsIntegral ℤ b ∧
      b * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s (e 2))) = 49 := by
  have unit : e 0 = fusionUnitClass ℂ := by
    have h := (categoryTable_laws ℂ e).1 0 0
    rw [table,((selfDualTable_laws 1 1 1 0).mpr (by decide)).2.1] at h
    by_contra ne
    simp [Equiv.symm_apply_eq,Ne.symm ne] at h
  obtain ⟨p,hp⟩ := cubic_categorification_spherical e unit table
  let a (i : Fin 3) := pivotalDimension ℂ p (e i).rep
  have du : a 0 = 1 := by
    dsimp only [a]
    rw [unit]
    exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have am (i j : Fin 3) : a i * a j = ∑ k, (selfDualTable 1 1 1 0 i j k : ℂ) * a k := by
    rw [← table]
    change pivotalDimension ℂ p _ * pivotalDimension ℂ p _ = _
    rw [← pivotalDimension_tensor,pivotalDimension_sum_simples,← Equiv.sum_comp e]
    rfl
  have y : a 2 ^ 2 = 1 + a 1 := by simpa [selfDualTable,Fin.sum_univ_three,du,pow_two] using am 2 2
  have xy : a 1 * a 2 = a 1 + a 2 := by simpa [selfDualTable,Fin.sum_univ_three] using am 1 2
  have poly : a 2 ^ 3 - a 2 ^ 2 - 2 * a 2 + 1 = 0 := by
    linear_combination (a 2 - 1) * y + xy
  have int : IsIntegral ℤ (a 2) := pivotalDimension_isIntegral ℂ p _
  have move := DyadicMotion.cubic int poly
  have nz : a 2 ^ 2 ≠ 0 := by simpa using move.nonnatural 0
  have dim : (4 - a 2 ^ 2) * categoricalDimOfIso ℂ s = 7 := by
    rw [intrinsic_eq_spherical s p hp,← Equiv.sum_comp e,Fin.sum_univ_three]
    change (4 - a 2 ^ 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) = 7
    rw [du,show a 1 = a 2 ^ 2 - 1 by linear_combination -y]
    linear_combination (-(a 2)^3 - (a 2)^2 + 2 * a 2 + 1) * poly
  rw [squaredNorm_eq_pivotal_sq p hp]
  refine ⟨selfDualSimples_of_table e unit table (e 2),move,(4 - a 2 ^ 2)^2 * a 2 ^ 2,
    (((show IsIntegral ℤ (4 : ℂ) by exact_mod_cast (isIntegral_natCast (B := ℂ) 4)).sub
      (int.pow 2)).pow 2).mul (int.pow 2),?_⟩
  change _ * (_ / a 2 ^ 2) = _
  rw [mul_assoc,mul_div_cancel₀ _ nz,← mul_pow,dim]
  norm_num

end CatLib.Frobenius.DeligneExchange
