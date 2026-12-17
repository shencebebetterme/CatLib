/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Vafa.Channels
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Twists under tensoring with a central sign -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter CategoryTheory.BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [BraidedCategory C]

/-- The hexagons square the monodromy scalar when the first factor is doubled. -/
theorem doubleBraiding_square_left (X Y : C) (z : ℂ)
    (h : (doubleBraiding X Y).hom = z • 𝟙 _) :
    (doubleBraiding (X ⊗ X) Y).hom = z^2 • 𝟙 _ := by
  change (β_ X Y).hom ≫ (β_ Y X).hom = _ at h
  change (β_ (X ⊗ X) Y).hom ≫ (β_ Y (X ⊗ X)).hom = _
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h]
  simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, h]
  simp [pow_two, smul_smul]

/-- Tensoring a simple by a self-centralizing invertible object of order two
preserves the square of its twist. -/
theorem twistSquare_tensor_orderTwo (r : RibbonStructure C) (X Y : C) [Simple X] [Simple Y]
    (e : X ⊗ X ≅ 𝟙_ C) (self : (doubleBraiding X X).hom = 𝟙 _) :
    let : (tensorLeft X).IsEquivalence := (tensorLeftEquivalenceOfInverse e e).isEquivalence_functor
    let : Simple (X ⊗ Y) := simple_obj (tensorLeft X) Y
    twistScalar ℂ r (SimpleClass.of (X ⊗ Y))^2 = twistScalar ℂ r (SimpleClass.of Y)^2 := by
  let : (tensorLeft X).IsEquivalence := (tensorLeftEquivalenceOfInverse e e).isEquivalence_functor
  let : Simple (X ⊗ Y) := simple_obj (tensorLeft X) Y
  let a := twistScalar ℂ r (SimpleClass.of X)
  let b := twistScalar ℂ r (SimpleClass.of Y)
  let c := twistScalar ℂ r (SimpleClass.of (X ⊗ Y))
  have scalar (A : C) [Simple A] :
      (twistScalar ℂ r (SimpleClass.of A)) • 𝟙 A = r.θ.hom.app A := Vafa.twist_of_simple ℂ r A
  have balanced (A B : C) [Simple A] [Simple B] :
      r.θ.hom.app (A ⊗ B) = (twistScalar ℂ r (SimpleClass.of A) * twistScalar ℂ r (SimpleClass.of B)) •
        (doubleBraiding A B).hom := by
    rw [r.tensor, ← scalar A, ← scalar B, MonoidalCategory.tensorHom_def]
    simp [smul_smul, mul_comm]
  have norm : a^2 = 1 := by
    have nat := r.θ.hom.naturality e.hom
    change e.hom ≫ r.θ.hom.app (𝟙_ C) = r.θ.hom.app (X ⊗ X) ≫ e.hom at nat
    rw [twist_tensorUnit r.toBraidingTwist, balanced, self, Linear.smul_comp] at nat
    simp only [Functor.id_obj, Category.comp_id, Category.id_comp] at nat
    have ne : e.hom ≠ 0 := by
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
      exact fun h => id_nonzero (𝟙_ C) (by simpa [h] using e.inv_hom_id.symm)
    apply smul_left_injective ℂ ne
    simpa only [pow_two, one_smul] using nat.symm
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id ℂ (doubleBraiding X Y).hom
  have mono {U : C} (v : U ≅ 𝟙_ C) : (doubleBraiding U Y).hom = 𝟙 _ := by
    apply (cancel_epi (v.inv ▷ Y)).mp
    simp [doubleBraiding]
  have zsq : z^2 = 1 := by
    have eq := (doubleBraiding_square_left X Y z hz.symm).symm.trans (mono e)
    let : Simple ((X ⊗ X) ⊗ Y) := Simple.of_iso ((whiskerRightIso e Y) ≪≫ λ_ Y)
    apply smul_left_injective ℂ (id_nonzero ((X ⊗ X) ⊗ Y))
    simpa only [one_smul] using eq
  have calcC : c = (a*b)*z := by
    apply smul_left_injective ℂ (id_nonzero (X ⊗ Y))
    exact (scalar (X ⊗ Y)).trans ((balanced X Y).trans (by rw [← hz, smul_smul]))
  change c^2 = b^2
  rw [calcC, mul_pow, mul_pow, norm, zsq, one_mul, mul_one]

end CatLib
