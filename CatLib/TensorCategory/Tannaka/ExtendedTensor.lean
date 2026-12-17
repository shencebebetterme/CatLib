/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:04:56 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.ExtendedCoordinates
public import CatLib.TensorCategory.CoendReconstruction.Coefficients

/-! # Tensor coordinates after extension of scalars -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.FieldExtension

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u

variable {K Ω : Type u} [Field K] [Field Ω] (σ : K →+* Ω)
    (V W : ModuleCat.{u} K)

open MatrixCoefficient

theorem tensor_ext {Z : ModuleCat.{u} Ω}
    {f g : (ModuleCat.extendScalars σ).obj V ⊗ (ModuleCat.extendScalars σ).obj W ⟶ Z}
    (h : ∀ x y, f (vector σ V x ⊗ₜ[Ω] vector σ W y) =
      g (vector σ V x ⊗ₜ[Ω] vector σ W y)) : f = g := by
  let E := ModuleCat.extendScalars σ
  apply (cancel_epi (δ E V W)).mp
  apply vector_ext σ (V ⊗ W)
  let := σ.toAlgebra
  intro t
  induction t using TensorProduct.inductionOn with
  | add u v hu hv =>
    have ha : vector σ (V ⊗ W) (u + v) = vector σ _ u + vector σ _ v :=
      TensorProduct.tmul_add _ _ _
    rw [ha, map_add, map_add, hu, hv]
  | tmul x y => exact h x y

theorem tensorator_vector (x : V) (y : W) :
    μ (ModuleCat.extendScalars σ) V W (vector σ V x ⊗ₜ[Ω] vector σ W y) =
      vector σ (V ⊗ W) (x ⊗ₜ[K] y) :=
  (Functor.Monoidal.μIso (ModuleCat.extendScalars σ) V W).toLinearEquiv.apply_symm_apply
    (vector σ (V ⊗ W) (x ⊗ₜ[K] y))

variable {C : Type*} [Category* C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{u} K)
    [F.Monoidal]

theorem unit_vector :
    ε (F ⋙ ModuleCat.extendScalars σ) 1 = vector σ (F.obj (𝟙_ C)) (ε F 1) := rfl

theorem tensor_vector (X Y : C) (x : F.obj X) (y : F.obj Y) :
    μ (F ⋙ ModuleCat.extendScalars σ) X Y
      (vector σ (F.obj X) x ⊗ₜ[Ω] vector σ (F.obj Y) y) =
        vector σ (F.obj (X ⊗ Y)) (tensorVector F X Y x y) := by
  rw [comp_μ, ModuleCat.comp_apply]
  erw [tensorator_vector σ (F.obj X) (F.obj Y) x y,map_vector]
  rfl

theorem tensor_form (X Y : C) (φ : Dual K (F.obj X)) (ψ : Dual K (F.obj Y)) :
    form σ (F.obj (X ⊗ Y)) (tensorForm F X Y φ ψ) =
      tensorForm (F ⋙ ModuleCat.extendScalars σ) X Y
        (form σ (F.obj X) φ) (form σ (F.obj Y) ψ) := by
  let G := F ⋙ ModuleCat.extendScalars σ
  let f : G.obj (X ⊗ Y) ⟶ ModuleCat.of Ω Ω :=
    ModuleCat.ofHom (form σ _ (tensorForm F X Y φ ψ))
  let g : G.obj (X ⊗ Y) ⟶ ModuleCat.of Ω Ω :=
    ModuleCat.ofHom (tensorForm G X Y (form σ _ φ) (form σ _ ψ))
  suffices f = g from congrArg ModuleCat.Hom.hom this
  apply (cancel_epi (μ G X Y)).mp
  apply tensor_ext σ (F.obj X) (F.obj Y)
  intro x y
  change form σ _ (tensorForm F X Y φ ψ)
      (μ (F ⋙ ModuleCat.extendScalars σ) X Y (vector σ _ x ⊗ₜ[Ω] vector σ _ y)) =
    tensorForm G X Y (form σ _ φ) (form σ _ ψ)
      ((μ G X Y).hom (vector σ _ x ⊗ₜ[Ω] vector σ _ y))
  rw [tensorForm_apply]
  erw [form_vector σ _ φ x, form_vector σ _ ψ y, tensor_vector, form_vector,
    tensorVector_apply, tensorForm_apply, map_mul]

variable [∀ X, FiniteDimensional K (F.obj X)]

/-- Products of two original covectors still separate extended tensor vectors. -/
theorem tensor_form_ext (X Y : C)
    {x y : (ModuleCat.extendScalars σ).obj (F.obj (X ⊗ Y))}
    (h : ∀ φ ψ, form σ _ (tensorForm F X Y φ ψ) x =
      form σ _ (tensorForm F X Y φ ψ) y) : x = y := by
  apply form_ext σ (F.obj (X ⊗ Y))
  intro φ
  obtain ⟨ψ,hψ⟩ := LinearMap.dualMap_surjective_of_injective
    (f := (δ F X Y).hom) ((ModuleCat.mono_iff_injective _).mp inferInstance) φ
  obtain ⟨v,hv⟩ := (TensorProduct.dualDistribEquiv K (F.obj X) (F.obj Y)).surjective ψ
  change (TensorProduct.dualDistribEquiv K _ _).toLinearMap v = ψ at hv
  rw [TensorProduct.toLinearMap_dualDistribEquiv] at hv
  rw [← hψ, ← hv]
  clear hψ hv
  have add (a b : Dual K (F.obj (X ⊗ Y))) : form σ _ (a + b) = form σ _ a + form σ _ b := by
    let := σ.toAlgebra
    exact map_add (TensorProduct.isBaseChange K (F.obj (X ⊗ Y)) Ω).toDual _ _
  induction v using TensorProduct.inductionOn with
  | add v w hv hw =>
    rw [map_add, map_add, add, LinearMap.add_apply, LinearMap.add_apply, hv, hw]
  | tmul φ ψ => exact h φ ψ

end CatLib.Tannaka.FieldExtension
