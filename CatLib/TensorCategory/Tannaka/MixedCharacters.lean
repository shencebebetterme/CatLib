/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:39:20 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedAlgebra
public import CatLib.TensorCategory.Tannaka.Uniqueness

/-! # Characters of the mixed coend are tensor isomorphisms

Under rigidity every monoidal transformation is invertible. For super
fiber functors every character of the mixed coefficient algebra makes
the transformation even.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open Tannaka
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [EssentiallySmall.{u} C] [Abelian C] [Linear k C]
  (F G : C ⥤ ModuleCat.{u} k) [F.Monoidal] [G.Monoidal]
  [HasColimit (mixedDual F G)] [PreservesFiniteLimits F]
  [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  [∀ X, FiniteDimensional k (G.obj X)] (χ : Mixed F G →ₐ[k] k)

/-- The natural transformation recovered from a character of the mixed algebra. -/
abbrev transform : F ⟶ G := mixedTransformation F G χ.toLinearMap

theorem eval (X : C) (x : F.obj X) (φ : Dual k (G.obj X)) :
    φ (((transform F G χ).app X).hom x) = χ (mixedCoeff F G X x φ) :=
  mixedComponent_apply F G χ.toLinearMap X φ x

instance transform_monoidal : (transform F G χ).IsMonoidal where
  unit := by
    apply (cancel_mono (η G)).mp
    rw [Functor.Monoidal.ε_η]
    apply ModuleCat.hom_ext
    apply (LinearMap.ringLmapEquivSelf k k k).injective
    change (η G).hom (((transform F G χ).app _).hom ((ε F).hom (1 : k))) = 1
    exact (eval F G χ (𝟙_ C) ((ε F).hom (1 : k)) (η G).hom).trans (map_one χ)
  tensor X Y := by
    apply (cancel_mono (δ G X Y)).mp
    rw [Category.assoc ((transform F G χ).app X ⊗ₘ _), Functor.Monoidal.μ_δ, Category.comp_id]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change (δ G X Y).hom (((transform F G χ).app _).hom ((μ F X Y).hom (x ⊗ₜ[k] y))) =
      ((transform F G χ).app X).hom x ⊗ₜ[k] ((transform F G χ).app Y).hom y
    apply FiniteDual.tensor_ext id id (fun _ _ h => (evalEquiv k (G.obj X)).injective
      (LinearMap.ext h)) (fun _ _ h => (evalEquiv k (G.obj Y)).injective (LinearMap.ext h))
    intro φ ψ
    change copair (F := G) φ ψ
      (((transform F G χ).app _).hom ((μ F X Y).hom (x ⊗ₜ[k] y))) =
      φ (((transform F G χ).app X).hom x) * ψ (((transform F G χ).app Y).hom y)
    rw [eval, eval, eval, ← map_mul, coeff_mul, tensorForm_eq]
    rfl

variable {F G} [RightRigidCategory C] [BraidedCategory C] [NeZero (2 : k)]
    {z : TensorAut F} {t : TensorAut G}

theorem exists_evenIso (hF : IsSuperFiberFunctor F z) (hG : IsSuperFiberFunctor G t)
    (χ : Mixed F G →ₐ[k] k) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X := by
  let := isIso_of_monoidal (transform F G χ)
  refine ⟨asIso (transform F G χ), transform_monoidal F G χ, fun X => ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (evalEquiv k (G.obj X)).injective
  apply LinearMap.ext
  intro φ
  change φ (((transform F G χ).app X).hom ((z.asIso.hom.hom.app X).hom x)) =
    (φ.comp (t.asIso.hom.hom.app X).hom) (((transform F G χ).app X).hom x)
  rw [eval]
  exact ((coefficients F G).character_even hF hG χ X x φ).trans
    (eval F G χ X x (φ.comp (t.asIso.hom.hom.app X).hom)).symm

end CatLib.MatrixCoefficient.Mixed
