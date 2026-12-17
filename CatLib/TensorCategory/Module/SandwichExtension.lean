/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:17:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.DeligneEndFamily
public import CatLib.TensorCategory.Module.SandwichPair
public import CatLib.CategoryTheory.Abelian.DeligneBiexact

/-! # Extending the sandwich action of exterior pairs

First fix the middle argument. The Deligne lift is exact in the acting
variable by Proposition 1.11.2(v). Separate right exactness in the middle
argument descends along the equivalence on natural transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite Limits DeligneTensorProduct
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe u v l
variable {k : Type l} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {E : Type*} [Category* E] [Abelian E] [Linear k E]
    (T : DeligneTensorProduct.{v,u} k C Cᴹᵒᵖ E)

/-- Sandwiching a fixed object by a pure pair. -/
def orbitSandwich (k : Type l) [Field k] (C : Type u) [Category.{v} C] [FiniteMultitensorCategory k C] :
    C ⥤ C × Cᴹᵒᵖ ⥤ C :=
  (pureSandwich k C ⋙ (rightExactLinear k C C).ι).flip

/-- Identification of the left slice, including the trivially varying right factor. -/
def orbitLeft (m : C) (Y : Cᴹᵒᵖ) :
    Prod.sectL C Y ⋙ (orbitSandwich k C).obj m ≅ tensorRight m ⋙ tensorRight Y.unmop :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Z f
    change ((f ▷ m) ⊗ₘ 𝟙 Y.unmop) ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ m ▷ Y.unmop
    simp)

def orbitRight (m X : C) :
    Prod.sectR X Cᴹᵒᵖ ⋙ (orbitSandwich k C).obj m ≅ unmopFunctor C ⋙ tensorLeft (X ⊗ m) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro Y Z f
    change ((𝟙 X ▷ m) ⊗ₘ f.unmop) ≫ 𝟙 _ = 𝟙 _ ≫ (X ⊗ m) ◁ f.unmop
    simp)

theorem orbitBilinear (m : C) :
    rightExactBilinear k C Cᴹᵒᵖ C ((orbitSandwich k C).obj m) := by
  let : (unmopFunctor C).IsEquivalence := inferInstanceAs (unmopEquiv C).functor.IsEquivalence
  exact ⟨fun Y => ⟨preservesFiniteColimits_of_natIso (orbitLeft (k := k) m Y).symm,
      Functor.linear_of_iso k (orbitLeft (k := k) m Y).symm⟩,
    fun X => ⟨preservesFiniteColimits_of_natIso (orbitRight (k := k) m X).symm,
      Functor.linear_of_iso k (orbitRight (k := k) m X).symm⟩⟩

/-- The family of lifted right exact endofunctors, before equipping it
with the monoidal structure. -/
def sandwichExtension : E ⥤ RightExactLinearFunctor k C C :=
  (rightExactLinear k C C).lift (T.liftParam (orbitSandwich k C) orbitBilinear).flip
    (T.liftParam_rex_flip (orbitSandwich k C) orbitBilinear
      (fun P => ((pureSandwich k C).obj P).property))

theorem sandwichExtension_rex : EndFamily.Rex (sandwichExtension T) :=
  T.liftParam_rex (orbitSandwich k C) orbitBilinear

/-- The comparison on pure pairs is also natural in the middle object. -/
def sandwichComparison : T.tensor.obj ⋙ sandwichExtension T ≅ pureSandwich k C :=
  let e := (flipFunctor _ _ _).mapIso (T.liftParamIso (orbitSandwich k C) orbitBilinear)
  NatIso.ofComponents (fun P => ObjectProperty.isoMk _ (e.app P))
    (fun f => ObjectProperty.hom_ext _ (e.hom.naturality f))

end CatLib.InternalHochschild

namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v l
variable {k : Type l} [Field k] {C : Type (max (v+1) l)} [Category.{v} C]
    [FiniteMultitensorCategory k C]
    {E : Type*} [Category.{v} E] [Abelian E] [Linear k E] [LocallyFinite k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E)

/-- With a split finite multitensor category, every orbit is exact. -/
theorem sandwichExtension_exact (s : IsSplit k C) (m : C) :
    PreservesFiniteLimits (sandwichExtension T ⋙ (rightExactLinear k C C).ι ⋙
      (evaluation C C).obj m) := by
  refine T.lift_preservesFiniteLimits s
    ⟨(orbitSandwich k C).obj m, orbitBilinear m⟩ ?_ ?_
  · intro Y
    let := (tensorRightAdjunction (ᘁm) m).isRightAdjoint
    let := (tensorRightAdjunction (ᘁY.unmop) Y.unmop).isRightAdjoint
    exact preservesFiniteLimits_of_natIso (orbitLeft (k := k) m Y).symm
  · intro X
    let : (unmopFunctor C).IsEquivalence := inferInstanceAs (unmopEquiv C).functor.IsEquivalence
    let := (tensorLeftAdjunction (X ⊗ m) ((X ⊗ m)ᘁ)).isRightAdjoint
    exact preservesFiniteLimits_of_natIso (orbitRight (k := k) m X).symm

end CatLib.InternalHochschild
