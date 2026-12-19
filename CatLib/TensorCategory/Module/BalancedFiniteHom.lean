/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:52:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedLinear
public import CatLib.TensorCategory.Module.VectorRestriction
public import CatLib.CategoryTheory.Abelian.BilinearGeneratorExtension
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint

/-! # Finiteness of balanced transformations -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory Limits Opposite
open scoped CategoryTheory.Prod MonoidalRightAction MonoidalLeftAction
set_option maxHeartbeats 650000
universe v
variable {k : Type v} [Field k] {A B M N : Type*} [Category* A]
    [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalRightAction A B] [MonoidalLeftAction A M]
    [Abelian B] [Linear k B] [FiniteAbelianCategory k B]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Evaluation on one generating pair embeds the space of balanced
transformations in a finite-dimensional space of linear maps. -/
theorem finite_hom (F G : RightExactBalancedFunctor A B M (ModuleCat.{v} k) k)
    (hF : finiteBalancedValues k A B M F) (hG : finiteBalancedValues k A B M G) :
    FiniteDimensional k (F.obj ⟶ G.obj) := by
  obtain ⟨P,_,s⟩ := FiniteAbelianCategory.exists_projective_separator (C := B) k
  obtain ⟨Q,_,t⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  have p : GeneratesByFiniteSums P := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k P X s⟩
  have q : GeneratesByFiniteSums Q := fun Y => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k Q Y t⟩
  let U := F.obj.toFunctor.obj (P,Q)
  let W := G.obj.toFunctor.obj (P,Q)
  let : FiniteDimensional k U := hF P Q
  let : FiniteDimensional k W := hG P Q
  let L : (F.obj ⟶ G.obj) →ₗ[k] (U →ₗ[k] W) := {
    toFun := fun α => (α.hom.app (P,Q)).hom
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective L
  intro α β h
  apply Hom.ext
  exact RightExactBilinearFunctor.natTrans_ext_on_pair p q
    (F := ⟨_,F.property⟩) (G := ⟨_,G.property⟩) (ModuleCat.hom_ext h)
end CatLib.BalancedBifunctor
