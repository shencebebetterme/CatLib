/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:55:00 +08:00
-/
module

public import CatLib.FusionCategory.InvertibleSummand
public import CatLib.TensorCategory.Condensation.AdjointAlgebra

/-! # Multiplication by invertible summands under adjunctions

A nonzero map from an invertible object into a connected étale algebra
acts injectively by left multiplication. This nonvanishing property passes
to subalgebras and monoidal right adjoints, even if the image algebra
has not been shown to be separable.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]

section
variable [MonoidalCategory C] [HasZeroMorphisms C]

/-- Multiplication by a nonzero invertible summand annihilates no nonzero map. -/
def NonzeroInvertibleProducts (A : C) [MonObj A] : Prop :=
  ∀ ⦃J X : C⦄ ⦃j : J ⟶ A⦄ ⦃i : X ⟶ A⦄,
    IsTensorInvertible J → j ≠ 0 → i ≠ 0 → (j ⊗ₘ i) ≫ μ[A] ≠ 0

theorem NonzeroInvertibleProducts.of_mono {A B : C} [MonObj A] [MonObj B]
    (h : NonzeroInvertibleProducts B) (f : A ⟶ B) [IsMonHom f] [Mono f] :
    NonzeroInvertibleProducts A := by
  intro J X j i inv hj hi z
  apply h (j := j ≫ f) (i := i ≫ f) inv
  · exact fun e => hj ((cancel_mono f).mp (by rw [e, zero_comp]))
  · exact fun e => hi ((cancel_mono f).mp (by rw [e, zero_comp]))
  rw [← tensorHom_comp_tensorHom_assoc, ← IsMonHom.mul_hom f, ← Category.assoc, z, zero_comp]

variable [MonoidalCategory D] [HasZeroMorphisms D] {F : C ⥤ D} [F.Monoidal]
    [F.PreservesZeroMorphisms] {R : D ⥤ C} [R.LaxMonoidal]

/-- The counit transports nonvanishing to the lax monoidal right adjoint. -/
theorem NonzeroInvertibleProducts.rightAdjoint {B : D} [MonObj B]
    (h : NonzeroInvertibleProducts B) (a : F ⊣ R) [a.IsMonoidal] :
    NonzeroInvertibleProducts (R.mapMon.obj (Mon.mk B)).X := by
  let T := R.mapMon.obj (Mon.mk B)
  have nz {X : C} {j : X ⟶ T.X} (hj : j ≠ 0) : F.map j ≫ a.counit.app B ≠ 0 := by
    intro eq
    apply hj
    apply (a.homEquiv X B).symm.injective
    rw [a.homEquiv_counit, a.homEquiv_counit, F.map_zero, zero_comp]
    exact eq
  intro J X j i inv hj hi z
  apply h (inv.map F) (nz hj) (nz hi)
  let f : (F.mapMon.obj T).X ⟶ B := a.counit.app B
  let : IsMonHom f := isMonHom_counit a (Mon.mk B)
  rw [← tensorHom_comp_tensorHom_assoc, ← IsMonHom.mul_hom f]
  change (F.map j ⊗ₘ F.map i) ≫ (Functor.LaxMonoidal.μ F T.X T.X ≫ F.map μ[T.X]) ≫ f = 0
  rw [Category.assoc, Functor.LaxMonoidal.μ_natural_assoc, ← F.map_comp_assoc,
    z, F.map_zero, zero_comp, comp_zero]

end

theorem IsConnectedEtaleAlgebraObject.nonzeroInvertibleProducts
    {k : Type*} [Field k] [FusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) : NonzeroInvertibleProducts A :=
  fun _ _ _ _ inv hj hi => h.mul_ne_zero_of_invertible_summand inv hj hi

end CatLib
