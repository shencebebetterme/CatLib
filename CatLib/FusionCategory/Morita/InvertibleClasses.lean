/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:34:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCategoryEquivalence
public import CatLib.TensorCategory.Module.InvertibleBimoduleCategory
public import CatLib.FusionCategory.RegularDual

/-! # Equivalence classes of invertible bimodule categories

A finite semisimple bimodule category is invertible if it has a two-sided
inverse for the balanced relative Deligne product, with the regular outer
actions on both products. Representatives are identified by equivalences
respecting both actions and the interchange.
See ENO, *Fusion categories and homotopy theory*, §§3–4.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
universe u v
section
variable (k : Type*) [Field k] (C D : Type*) [Category* C] [Category* D] [MultifusionCategory k C] [MultifusionCategory k D]

/-- A finite semisimple `(C,D)`-bimodule category with separately right-exact
`k`-linear actions `(X,m) ↦ X · m` and `(m,Y) ↦ m · Y`. -/
structure FiniteSemisimpleBimoduleCategory where
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [finiteAbelian : FiniteAbelianCategory k carrier]
  semisimple : ∀ m : carrier, IsFiniteSemisimple m
  [leftAction : MonoidalLeftAction C carrier]
  [rightAction : MonoidalRightAction D carrier]
  [bimodule : BimoduleCategory C D carrier]
  leftAt (m : carrier) : rightExactLinear k C carrier (MonoidalLeftAction.actionRight C m)
  leftBy (X : C) : rightExactLinear k carrier carrier (MonoidalLeftAction.actionLeft carrier X)
  rightAt (m : carrier) : rightExactLinear k D carrier (MonoidalRightAction.actionLeft D m)
  rightBy (Y : D) : rightExactLinear k carrier carrier (MonoidalRightAction.actionRight carrier Y)

attribute [instance] FiniteSemisimpleBimoduleCategory.category FiniteSemisimpleBimoduleCategory.abelian
  FiniteSemisimpleBimoduleCategory.linear FiniteSemisimpleBimoduleCategory.finiteAbelian
  FiniteSemisimpleBimoduleCategory.leftAction FiniteSemisimpleBimoduleCategory.rightAction
  FiniteSemisimpleBimoduleCategory.bimodule

namespace FiniteSemisimpleBimoduleCategory
/-- The regular bimodule uses the two translations `X ⊗ (−)` and `(−) ⊗ Y`. -/
def regular : FiniteSemisimpleBimoduleCategory k C C where
  carrier := C
  semisimple := IsMultifusionCategory.semisimple (k := k)
  leftAt m := ⟨inferInstanceAs (PreservesFiniteColimits (tensorRight m)), inferInstanceAs ((tensorRight m).Linear k)⟩
  leftBy X := ⟨inferInstanceAs (PreservesFiniteColimits (tensorLeft X)), inferInstanceAs ((tensorLeft X).Linear k)⟩
  rightAt m := ⟨inferInstanceAs (PreservesFiniteColimits (tensorLeft m)), inferInstanceAs ((tensorLeft m).Linear k)⟩
  rightBy Y := ⟨inferInstanceAs (PreservesFiniteColimits (tensorRight Y)), inferInstanceAs ((tensorRight Y).Linear k)⟩

variable {k C D} (M N : FiniteSemisimpleBimoduleCategory.{u,v} k C D)

/-- The two outer actions of a finite semisimple bimodule are linear and
preserve finite colimits. These instances also apply to every relative product. -/
instance preservesFiniteColimits_leftBy (X : C) :
    PreservesFiniteColimits (MonoidalLeftAction.actionLeft M.carrier X) := (M.leftBy X).1

instance linear_leftBy (X : C) :
    (MonoidalLeftAction.actionLeft M.carrier X).Linear k := (M.leftBy X).2

instance preservesFiniteColimits_rightBy (Y : D) :
    PreservesFiniteColimits (MonoidalRightAction.actionRight M.carrier Y) := (M.rightBy Y).1

instance linear_rightBy (Y : D) :
    (MonoidalRightAction.actionRight M.carrier Y).Linear k := (M.rightBy Y).2

/-- The given bimodule is the relative product with the regular right factor,
`{}_C M ⊠_D D_D ≃ {}_C M_D`, including both outer actions. -/
def regularRightProduct : BimoduleTensorProduct k C D D M.carrier D M.carrier :=
  BimoduleTensorProduct.regularRight k
    (RelativeDeligneTensorProduct.rightExact_regularTensor k D M.carrier M.rightBy M.rightAt)

/-- A bimodule functor here is automatically `k`-linear: scalar multiplication
is the action of the corresponding scalar endomorphism of the tensor unit. -/
theorem functor_linear (F : BimoduleFunctor C D M.carrier N.carrier) : F.toFunctor.Linear k := by
  let (m : M.carrier) : (MonoidalLeftAction.actionRight C m).Linear k := (M.leftAt m).2
  let (n : N.carrier) : (MonoidalLeftAction.actionRight C n).Linear k := (N.leftAt n).2
  exact ModuleFunctor.linearOfAction k F.toModuleFunctor

end FiniteSemisimpleBimoduleCategory
end

variable (k : Type*) [Field k] (C D : Type*) [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
namespace FiniteSemisimpleBimoduleCategory
variable {k C D} (M : FiniteSemisimpleBimoduleCategory.{u,v} k C D)

/-- Invertibility means that both universal products with a reverse bimodule
are the regular bimodule categories, `M ⊠_D N ≃ C` and `N ⊠_C M ≃ D`. -/
def HasInverse : Prop := ∃ N : FiniteSemisimpleBimoduleCategory.{u,v} k D C,
  Nonempty (InverseBimoduleCategories.{v,u} k C D M.carrier N.carrier)

theorem regular_hasInverse : (regular k C).HasInverse :=
  ⟨regular k C, ⟨InverseBimoduleCategories.regular k C⟩⟩
end FiniteSemisimpleBimoduleCategory

/-- Representatives of an invertible interface are finite semisimple bimodule
categories admitting a two-sided relative-product inverse. -/
abbrev InvertibleBimoduleRepresentative := { M : FiniteSemisimpleBimoduleCategory.{u,v} k C D // M.HasInverse }

namespace InvertibleBimoduleRepresentative
variable {k C D}
instance setoid : Setoid (InvertibleBimoduleRepresentative.{u,v} k C D) where
  r M N := Nonempty (BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier)
  iseqv := ⟨fun _ => ⟨BimoduleCategoryEquivalence.refl ..⟩, fun h => h.map BimoduleCategoryEquivalence.symm,
    fun h j => h.elim fun e => j.map e.trans⟩
end InvertibleBimoduleRepresentative

/-- Equivalence classes of invertible `(C,D)`-bimodule categories. -/
def InvertibleBimoduleClass :=
  Quotient (inferInstance : Setoid (InvertibleBimoduleRepresentative.{u,v} k C D))

namespace InvertibleBimoduleClass
variable {k C D}
def of (M : InvertibleBimoduleRepresentative.{u,v} k C D) : InvertibleBimoduleClass k C D :=
  Quotient.mk _ M

/-- A two-sided inverse pair presents the class of its forward bimodule. -/
def ofInversePair (M : FiniteSemisimpleBimoduleCategory.{u,v} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{u,v} k D C)
    (p : InverseBimoduleCategories.{v,u} k C D M.carrier N.carrier) : InvertibleBimoduleClass k C D :=
  of ⟨M, N, ⟨p⟩⟩

/-- Equality of classes is exactly existence of a bimodule equivalence. -/
theorem of_eq_iff (M N : InvertibleBimoduleRepresentative.{u,v} k C D) :
    of M = of N ↔ Nonempty (BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier) := Quotient.eq

/-- The regular class is represented by the category acting on both sides by tensor product. -/
def regular (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C] : InvertibleBimoduleClass k C C :=
  of ⟨FiniteSemisimpleBimoduleCategory.regular k C, FiniteSemisimpleBimoduleCategory.regular_hasInverse⟩
end InvertibleBimoduleClass
end CatLib
