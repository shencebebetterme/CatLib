/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:40:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Cases
public import CatLib.Modular.NormalizedSymmetry
public import CatLib.CategoryTheory.Linear.BraidedTensorProduct
public import CatLib.CategoryTheory.Linear.MatrixBraiding

/-! # Frobenius divisibility for all braided fusion categories

A braiding lifts to the normalized cover because double duality preserves
crossings. Apply the center class equation there, and use Deligne powers
to remove the factor from the cover. This gives the intrinsic statement
without choosing a ribbon structure on the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter BalancedCover
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

section Cover
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)]
attribute [local instance] forgetMonoidal

/-- The original crossing intertwines the normalized lifts of both tensor products. -/
def coverCrossing (X Y : Cover C) : X ⊗ Y ≅ Y ⊗ X := by
  refine SphericalCover.isoMk (β_ X.obj Y.obj) ?_
  change (β_ X.obj Y.obj).hom ≫ (Y.lift.1.hom ⊗ₘ X.lift.1.hom) ≫ _ =
    ((X.lift.1.hom ⊗ₘ Y.lift.1.hom) ≫ _) ≫ _
  rw [Category.assoc, BraidedFusionTrace.doubleDualTensor_braiding,
    ← Category.assoc, ← Category.assoc (X.lift.1.hom ⊗ₘ Y.lift.1.hom)]
  exact (braiding_naturality X.lift.1.hom Y.lift.1.hom).symm =≫ _

/-- The hexagons on the sphericalization are detected by its faithful
forgetful functor. -/
@[instance_reducible] def coverBraiding (C : Type*) [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] [Fintype (SimpleClass C)] : BraidedCategory (Cover C) := by
  let F := SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := C)))
  refine BraidedCategory.ofFaithful F coverCrossing ?_
  intro X Y
  change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The modular center of the braided sphericalization gives a uniform
factor of four before amplification. -/
theorem braided_four_mul
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (i : SimpleClass C) :
    IsIntegral ℤ (4 * (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))) := by
  let := coverBraiding C
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  have h := divisibility_of_braided_spherical (coverPivotal C) (coverPivotal_spherical C)
  exact integral_four_mul_of_cover
    ((divisibility_iff_spherical _ (coverPivotal_spherical C)).mp h) s i

end Cover

open DeligneTensorProduct
attribute [local instance] fusionProductCategory

private theorem braided_amplification {C : Type 1} [Category.{0} C]
    [FusionCategory ℂ C] [BraidedCategory C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (i : SimpleClass C)
    (n : ℕ) {E : Type 1} [Category.{0} E] [FusionCategory ℂ E] [BraidedCategory E]
    (t : ∀ j : SimpleClass E, j.rep ≅ (doubleDual E).obj j.rep) (j : SimpleClass E) :
    IsIntegral ℤ (4 * ((categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i)) ^ n *
      (categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ (t j)))) := by
  induction n generalizing E with
  | zero =>
    let := SimpleClass.fintype ℂ E
    rw [pow_zero, one_mul]
    exact braided_four_mul t j
  | succ n ih =>
    let Q := FusionProduct ℂ C E
    let := SimpleClass.fintype ℂ Q
    let w := simpleDoubleDualIso (C := Q) ℂ
    have hx := ih w (pairClasses ℂ C E (i,j))
    rw [categoricalDim_deligne ℂ s t w, squaredNorm_pair ℂ i j (s i) (t j) w,
      mul_pow, ← div_mul_div_comm, ← mul_assoc (_ ^ n), ← pow_succ] at hx
    exact hx

/-- Theorem 1.1 for a braided category in the universes of the Deligne model. -/
theorem divisibility_of_braided_standard (C : Type 1) [Category.{0} C]
    [FusionCategory ℂ C] [BraidedCategory C] : Divisibility C := by
  intro s X _ u
  let i := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s i) u]
  apply isIntegral_of_integral_four_mul_pow
  rintro (_ | n) hn
  · exact (lt_irrefl _ hn).elim
  · rw [pow_succ]
    exact braided_amplification s i n s i

/-- Theorem 1.1 for a braided fusion category in arbitrary universes.
A pivotal or spherical structure on the base is unnecessary. -/
theorem divisibility_of_braided (C : Type*) [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] : Divisibility C := by
  obtain ⟨E, c, f, e, lin, ⟨mon⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let : e.inverse.Monoidal := e.inverseMonoidal
  let := BraidedCategory.ofFullyFaithful e.inverse
  exact Divisibility.of_equivalence e (divisibility_of_braided_standard E)

end CatLib.Frobenius
