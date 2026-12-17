/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:07:40 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedComparison
public import CatLib.TensorCategory.Tannaka.Uniqueness

/-! # The mixed comparison respects the unit and tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open Tannaka Tannaka.FieldExtension
set_option backward.isDefEq.respectTransparency false

universe u
variable {K Ω : Type u} [Field K] [Field Ω] {C : Type*} [Category* C] [MonoidalCategory C]
    (F G : C ⥤ ModuleCat.{u} K) [F.Monoidal] [G.Monoidal] [HasColimit (mixedDual F G)]
    [EssentiallySmall.{u} C] [Abelian C] [PreservesFiniteLimits F] [F.Additive] [G.Additive]
    [∀ X, FiniteDimensional K (G.obj X)] (χ : Mixed F G →+* Ω)

omit [EssentiallySmall.{u} C] [Abelian C] [G.Additive] [∀ X, FiniteDimensional K (G.obj X)] in
/-- The counit on the tensor unit is the extended counit. -/
theorem unit_form (σ : K →+* Ω) :
    form σ (G.obj (𝟙_ C)) (η G).hom = (η (G ⋙ ModuleCat.extendScalars σ)).hom := by
  let H := G ⋙ ModuleCat.extendScalars σ
  let f : H.obj (𝟙_ C) ⟶ 𝟙_ (ModuleCat.{u} Ω) := ModuleCat.ofHom (form σ _ (η G).hom)
  suffices f = η H from congrArg ModuleCat.Hom.hom this
  apply (cancel_epi (ε H)).mp
  rw [Functor.Monoidal.ε_η]
  apply ModuleCat.hom_ext
  apply (LinearMap.ringLmapEquivSelf Ω Ω Ω).injective
  change form σ _ (η G).hom (ε (G ⋙ ModuleCat.extendScalars σ) 1) = 1
  erw [unit_vector,form_vector]
  have e : (η G).hom (ε G 1) = 1 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.ε_η G)) 1
  exact (congrArg σ e).trans (map_one σ)

instance compareOver_monoidal : (compareOver F G χ).IsMonoidal where
  unit := by
    let σ := leftField F G χ
    let τ := rightField F G χ
    apply (cancel_mono (η (G ⋙ ModuleCat.extendScalars τ))).mp
    rw [Functor.Monoidal.ε_η]
    apply ModuleCat.hom_ext
    apply (LinearMap.ringLmapEquivSelf Ω Ω Ω).injective
    change (η (G ⋙ ModuleCat.extendScalars τ)).hom
      (compareAt F G χ _ (ε (F ⋙ ModuleCat.extendScalars σ) 1)) = 1
    erw [← unit_form G τ, unit_vector,compareAt_eval]
    exact map_one χ
  tensor X Y := by
    let σ := leftField F G χ
    let τ := rightField F G χ
    let H := G ⋙ ModuleCat.extendScalars τ
    apply tensor_ext σ (F.obj X) (F.obj Y)
    intro x y
    apply tensor_form_ext τ G X Y
    intro φ ψ
    change form τ _ (tensorForm G X Y φ ψ)
        (compareAt F G χ (X ⊗ Y) (μ (F ⋙ ModuleCat.extendScalars σ) X Y
          (vector σ _ x ⊗ₜ[Ω] vector σ _ y))) =
      form τ _ (tensorForm G X Y φ ψ)
        ((μ H X Y).hom (compareAt F G χ X (vector σ _ x) ⊗ₜ[Ω]
          compareAt F G χ Y (vector σ _ y)))
    erw [tensor_vector,compareAt_eval,tensor_form,tensorForm_apply,compareAt_eval,
      compareAt_eval,← map_mul,coeff_mul]

end CatLib.MatrixCoefficient.Mixed
