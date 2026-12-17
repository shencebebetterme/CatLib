/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.TensorCategory.FiniteTensor
public import CatLib.TensorCategory.Ribbon.RibbonTrace
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.TensorCategory.TensorStructure

/-! # Nonvanishing of the dimension of a simple object (BK Lemma 2.4.1) -/

@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]

/-- Suppose the simple object `U` occurs in the semisimple object `A` with Hom dimension
one. Any nonzero inclusion `i : U ⟶ A` followed by an epimorphism `p : A ⟶ U` is
nonzero: a section of `p` must be a scalar multiple of `i`. -/
theorem simplePairing_ne_zero {U A : C} [Simple U] (semi : IsFiniteSemisimple A)
    (dim : Module.finrank k (U ⟶ A) = 1) (i : U ⟶ A) (hi : i ≠ 0) (p : A ⟶ U) [Epi p] :
    i ≫ p ≠ 0 := by
  let _ := semi.isSplitEpi p
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp dim (section_ p)
  intro hz
  apply id_nonzero U
  rw [← IsSplitEpi.id p, ← hc, Linear.smul_comp, hz, smul_zero]

variable [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Simple (𝟙_ C)]

/-- In BK's split semisimple setting, a simple `X` has nonzero ribbon dimension.
Only the decomposition of `X ⊗ Xᘁ` and the scalar endomorphisms of `X` are used.
The result lives in the endomorphisms of the unit, before identifying them with `k`. -/
theorem simpleRibbonDimension_ne_zero (r : RibbonStructure C) (X : C) [Simple X]
    (semi : IsFiniteSemisimple (X ⊗ Xᘁ)) (scalars : Function.Bijective (algebraMap k (End X))) :
    (r.trace (𝟙 X)).asHom ≠ 0 := by
  let endEquiv := AlgEquiv.ofBijective (Algebra.ofId k (End X)) scalars
  let adjunction : (𝟙_ C ⟶ X ⊗ Xᘁ) ≃ₗ[k] (X ⟶ X) :=
    (tensorRightHomLinearEquiv k (𝟙_ C) X (Xᘁ) X).symm ≪≫ₗ
      Linear.homCongr k (λ_ X) (Iso.refl X)
  have dim : Module.finrank k (𝟙_ C ⟶ X ⊗ Xᘁ) = 1 := by
    rw [adjunction.finrank_eq, ← (End.linearEquiv (X := X) (R := k)).finrank_eq,
      ← endEquiv.toLinearEquiv.finrank_eq, Module.finrank_self]
  let cap := (r.θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ)
  have cup_ne_zero := (exactPairing_maps_ne_zero X (Xᘁ : C) (id_nonzero X)).1
  have _ := (coevaluation_mono_evaluation_epi X (Xᘁ : C) (id_nonzero X)).2
  have _ : Epi cap := by dsimp [cap]; infer_instance
  simpa only [RibbonStructure.trace_eq_closure, Category.id_comp, Functor.id_obj] using
    simplePairing_ne_zero k semi dim (η_ X (Xᘁ)) cup_ne_zero cap

end CatLib
