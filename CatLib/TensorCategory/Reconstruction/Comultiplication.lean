/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:16:58 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ExternalEnd
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence
public import CatLib.TensorCategory.FiberFunctor

/-! # Comultiplication on endomorphisms of a fiber functor (EGNO 5.2.1)

Precomposition with tensor product takes `a` to the family `a (X ⊗ Y)`.
Conjugating by the tensor comparison and using the inverse of the algebra
equivalence in EGNO 1.8.15 yields the coproduct. All three operations preserve
the algebra structure. Associativity of the comparison is needed only for
coassociativity, so the construction also applies to quasi-fiber functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k)

/-- Whisker a natural endomorphism by the tensor product in the source. -/
def tensorEnd : End F →ₐ[k] End (tensor C ⋙ F) where
  __ := ((Functor.whiskeringLeft (C × C) C (ModuleCat.{w} k)).obj (tensor C)).mapEnd F
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

/-- Present the tensor comparison as an isomorphism out of the external product. -/
def externalTensorIso (J : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F) :
    F ⊠ F ≅ tensor C ⋙ F :=
  NatIso.ofComponents (fun p => J.app p) (by
    intro p q f
    change (F.map f.1 ▷ F.obj p.2 ≫ F.obj q.1 ◁ F.map f.2) ≫ _ = _
    rw [← tensorHom_def]
    exact J.hom.naturality f)

/-- EGNO's intermediate endomorphism of the external product, whose components
are `J⁻¹ a J`. This algebra map exists before imposing any finiteness assumptions. -/
def externalComul (J : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F) :
    End F →ₐ[k] End (F ⊠ F) :=
  (endAlgEquivOfIso k (externalTensorIso k F J).symm).toAlgHom.comp (tensorEnd k F)

theorem externalComul_app (J : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F)
    (a : End F) (X Y : C) :
    (externalComul k F J a).asHom.app (X, Y) =
      J.hom.app (X, Y) ≫ a.asHom.app (X ⊗ Y) ≫ J.inv.app (X, Y) := rfl

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]

section LeftExact
variable [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- Reconstruction of a unital algebra coproduct from a natural tensor comparison. -/
def comulOfTensorIso (J : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F) :
    End F →ₐ[k] End F ⊗[k] End F :=
  (externalEndAlgEquiv k F F).symm.toAlgHom.comp (externalComul k F J)

theorem external_comulOfTensorIso (J : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F)
    (a : End F) :
    externalEndAlgEquiv k F F (comulOfTensorIso k F J a) = externalComul k F J a :=
  (externalEndAlgEquiv k F F).apply_symm_apply _

/-- Evaluation on pure tensors determines the reconstructed coproduct. -/
theorem comulOfTensorIso_apply (J : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F)
    (a : End F) {X Y : C} (x : F.obj X) (y : F.obj Y) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) (comulOfTensorIso k F J a) =
      (J.inv.app (X, Y)).hom ((a.asHom.app (X ⊗ Y)).hom ((J.hom.app (X, Y)).hom (x ⊗ₜ[k] y))) := by
  rw [← externalEndEvaluation_comp F F x y, LinearMap.comp_apply]
  change ((externalEndAlgEquiv k F F (comulOfTensorIso k F J a)).asHom.app (X, Y)).hom
    (x ⊗ₜ[k] y) = _
  rw [external_comulOfTensorIso, externalComul_app]
  rfl

variable [F.Monoidal]

/-- The algebra homomorphism Δ of EGNO 5.2.1 for a strong monoidal functor. -/
def comul : End F →ₐ[k] End F ⊗[k] End F :=
  comulOfTensorIso k F (Functor.Monoidal.μNatIso F)

/-- The action of Δ on the tensor product is conjugation by the tensorator. -/
theorem comul_app (a : End F) (X Y : C) :
    (externalEndAlgEquiv k F F (comul k F a)).asHom.app (X, Y) =
      (Functor.Monoidal.μIso F X Y).hom ≫ a.asHom.app (X ⊗ Y) ≫
        (Functor.Monoidal.μIso F X Y).inv := by
  rw [comul, external_comulOfTensorIso, externalComul_app]
  rfl

/-- The coproduct formula of EGNO p. 92, evaluated at a pair of vectors. -/
theorem comul_apply (a : End F) {X Y : C} (x : F.obj X) (y : F.obj Y) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) (comul k F a) =
      (Functor.Monoidal.μIso F X Y).inv.hom
        ((a.asHom.app (X ⊗ Y)).hom ((Functor.Monoidal.μIso F X Y).hom.hom (x ⊗ₜ[k] y))) :=
  comulOfTensorIso_apply k F (Functor.Monoidal.μNatIso F) a x y

end LeftExact

/-- The same algebra map for EGNO §5.12, using only the data bundled in the
quasi-fiber structure. Coassociativity is not asserted. -/
def quasiComul (J : QuasiFiberStructure k F) : End F →ₐ[k] End F ⊗[k] End F := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact comulOfTensorIso k F J.tensorIso

theorem quasiComul_apply (J : QuasiFiberStructure k F) (a : End F)
    {X Y : C} (x : F.obj X) (y : F.obj Y) :
    TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y) (quasiComul k F J a) =
      (J.tensorIso.inv.app (X, Y)).hom
        ((a.asHom.app (X ⊗ Y)).hom ((J.tensorIso.hom.app (X, Y)).hom (x ⊗ₜ[k] y))) := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  exact comulOfTensorIso_apply k F J.tensorIso a x y

end CatLib.FiberEnd
