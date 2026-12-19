/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:56:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedFiniteHom
public import CatLib.TensorCategory.Module.VectorExtension

/-! # Pure tensor presentations in finite relative Deligne products -/

@[expose] public section
noncomputable section
namespace CatLib.vectorRestriction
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
variable (S : RightExactBalancedFunctor A B M N k)

/-- Every object of a finite relative Deligne product is a quotient
of one pure tensor. Faithfulness on arbitrary vector tests suffices. -/
theorem pure_quotient [(relativeDeligneRestriction (ModuleCat.{v} k) k S).Faithful]
    (Z : N) : ∃ (b : B) (m : M) (f : S.obj.toFunctor.obj (b,m) ⟶ Z), Epi f := by
  obtain ⟨P,_,s⟩ := FiniteAbelianCategory.exists_projective_separator (C := B) k
  obtain ⟨Q,_,t⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  have p : GeneratesByFiniteSums P := fun X => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k P X s⟩
  have q : GeneratesByFiniteSums Q := fun Y => ⟨_,_,FiniteRightAdjoint.epi_basisDesc k Q Y t⟩
  let U := S.obj.toFunctor.obj (P,Q)
  have sep : IsSeparator U := by
    apply (Preadditive.isSeparator_iff U).mpr
    intro X Y f hf
    apply zero_of_pure_tensors S inferInstance
    intro b m g
    apply RightExactBilinearFunctor.hom_ext_on_pairs p q
      (⟨_,S.property⟩ : RightExactBilinearFunctor k B M N) (X := b) (Y := m)
    intro x y
    rw [← Category.assoc,hf,comp_zero]
  let F := Prod.sectL B Q ⋙ S.obj.toFunctor
  let : F.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (S.property.1 Q).1
  let W := fun _ : Fin (Module.finrank k (U ⟶ Z)) => P
  let d : (⨁ F.obj ∘ W) ⟶ Z := biproduct.desc (Module.finBasis k (U ⟶ Z))
  let : Epi d := FiniteRightAdjoint.epi_basisDesc k U Z sep
  exact ⟨⨁ W,Q,(F.mapBiproduct W).hom ≫ d,epi_comp _ d⟩

theorem finite_equivalence [(relativeDeligneRestriction (ModuleCat.{v} k) k S).IsEquivalence] :
    (vectorRestriction S).IsEquivalence :=
  of_universal S (pure_quotient S)
end CatLib.vectorRestriction
