/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:22:49 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Evaluation

/-! # Endomorphisms of a triple external product

The three-variable version of EGNO 1.8.15 uses just the original functor's
corepresenting object. The external product itself need not be additive
as a functor of the pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{w} k)
local notation "T" => End F ⊗[k] (End F ⊗[k] End F)

/-- The componentwise action on the right-associated triple external product. -/
def tripleEndAlgHom : T →ₐ[k] End (F ⊠ (F ⊠ F)) :=
  (externalEndAlgHom k F (F ⊠ F)).comp
    (Algebra.TensorProduct.map (AlgHom.id k (End F)) (externalEndAlgHom k F F))

theorem tripleEndAlgHom_tmul_app (a b c : End F) (X Y Z : C) :
    (tripleEndAlgHom k F (a ⊗ₜ[k] (b ⊗ₜ[k] c))).asHom.app (X, Y, Z) =
      a.asHom.app X ⊗ₘ (b.asHom.app Y ⊗ₘ c.asHom.app Z) := by
  rw [tripleEndAlgHom, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    externalEndAlgHom_tmul_app, externalEndAlgHom_tmul_app, AlgHom.id_apply]

/-- Evaluating the action at a triple of vectors is the tensor product of
the three evaluation maps. -/
theorem tripleEndAlgHom_apply (t : T) {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    TensorProduct.map (endEvaluation F X x)
      (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z)) t =
    ((tripleEndAlgHom k F t).asHom.app (X, Y, Z)).hom (x ⊗ₜ[k] (y ⊗ₜ[k] z)) := by
  have h := LinearMap.congr_fun (externalEndEvaluation_comp F (F ⊠ F) (Q := (Y, Z))
    x (y ⊗ₜ[k] z))
    (TensorProduct.map LinearMap.id (externalEndAlgHom k F F).toLinearMap t)
  conv_rhs at h =>
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
      externalEndEvaluation_comp]
  exact h.symm

private theorem triple_evaluation_injective {P : C} (v : F.obj P)
    (hv : ∀ X, Function.Surjective fun f : P ⟶ X => (F.map f).hom v) :
    Function.Injective (endEvaluation (F ⊠ (F ⊠ F)) (P, P, P) (v ⊗ₜ[k] (v ⊗ₜ[k] v))) := by
  intro a b hab
  refine End.ext (NatTrans.ext (funext fun (X, Y, Z) =>
    ModuleCat.MonoidalCategory.tensor_ext₃ fun x y z => ?_))
  obtain ⟨f, rfl⟩ := hv X x
  obtain ⟨g, rfl⟩ := hv Y y
  obtain ⟨h, rfl⟩ := hv Z z
  let u := Prod.mkHom f (Prod.mkHom g h)
  have natural (t : End (F ⊠ (F ⊠ F))) :
      (t.asHom.app (X, Y, Z)).hom
        ((F.map f).hom v ⊗ₜ[k] ((F.map g).hom v ⊗ₜ[k] (F.map h).hom v)) =
      ((F ⊠ (F ⊠ F)).map u).hom
        (endEvaluation (F ⊠ (F ⊠ F)) (P, P, P) (v ⊗ₜ[k] (v ⊗ₜ[k] v)) t) :=
    congrArg (fun w => ModuleCat.Hom.hom w (v ⊗ₜ[k] (v ⊗ₜ[k] v))) (t.asHom.naturality u)
  rw [natural a, natural b, hab]

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
  [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- The canonical triple action is an algebra equivalence. -/
def tripleEndAlgEquiv : T ≃ₐ[k] End (F ⊠ (F ⊠ F)) :=
  AlgEquiv.ofBijective (tripleEndAlgHom k F) (by
    constructor
    · intro a b hab
      apply tensor_ext k F
      intro X Y Z x y z
      rw [tripleEndAlgHom_apply, tripleEndAlgHom_apply, hab]
    · obtain ⟨P, E, hE⟩ := FiniteLeftAdjoint.vectorFunctor_represented k F
      let v := E P (𝟙 P)
      have hv : ∀ X, Function.Surjective fun f : P ⟶ X => (F.map f).hom v := by
        intro X
        simpa only [v, ← hE, Category.id_comp] using (E X).surjective
      have bij := endEvaluation_bijective F E hE
      intro t
      obtain ⟨a, ha⟩ :=
        (TensorProduct.map_bijective bij (TensorProduct.map_bijective bij bij)).surjective
          ((t.asHom.app (P, P, P)).hom (v ⊗ₜ[k] (v ⊗ₜ[k] v)))
      refine ⟨a, triple_evaluation_injective k F v hv ?_⟩
      exact (tripleEndAlgHom_apply k F a v v v).symm.trans ha)

end CatLib.FiberEnd
