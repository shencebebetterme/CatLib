/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:36:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildEnveloping
public import CatLib.CategoryTheory.Abelian.RightExactMonoidal

/-! # The regular action of exterior pairs on a tensor category -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteMultitensorCategory k C]
attribute [local instance] FiniteMultitensorCategory.reverseTensor

/-- Tensor on the left and on the right by the entries of an exterior pair. -/
def pureSandwich : C × Cᴹᵒᵖ ⥤ RightExactLinearFunctor k C C where
  obj P := ⟨tensorLeft P.1 ⋙ tensorRight P.2.unmop, ⟨inferInstanceAs (PreservesFiniteColimits (tensorLeft P.1 ⋙ tensorRight P.2.unmop)),inferInstance⟩⟩
  map {P Q} f := ⟨{
    app M := (f.1 ▷ M) ⊗ₘ f.2.unmop
    naturality {M N} g := by
      change ((P.1 ◁ g) ▷ P.2.unmop) ≫ (f.1 ▷ N ⊗ₘ f.2.unmop) =
        (f.1 ▷ M ⊗ₘ f.2.unmop) ≫ (Q.1 ◁ g) ▷ Q.2.unmop
      rw [← tensorHom_id (P.1 ◁ g),← tensorHom_id (Q.1 ◁ g),tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id,whisker_exchange] }⟩
  map_id P := by
    apply ObjectProperty.hom_ext
    ext M
    change ((𝟙 P.1) ▷ M ⊗ₘ 𝟙 P.2.unmop) = 𝟙 _
    simp
  map_comp {P Q R} f g := by
    apply ObjectProperty.hom_ext
    ext M
    change ((f.1 ≫ g.1) ▷ M ⊗ₘ (f.2.unmop ≫ g.2.unmop)) = (f.1 ▷ M ⊗ₘ f.2.unmop) ≫ (g.1 ▷ M ⊗ₘ g.2.unmop)
    rw [comp_whiskerRight,tensorHom_comp_tensorHom]

def sandwichUnit :
    (𝟙_ (RightExactLinearFunctor k C C)) ≅ (pureSandwich k C).obj (𝟙_ _) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun M => (λ_ M).symm ≪≫ (ρ_ ((𝟙_ C) ⊗ M)).symm) (by
    intro X Y f
    change f ≫ (λ_ Y).inv ≫ (ρ_ _).inv = ((λ_ X).inv ≫ (ρ_ _).inv) ≫ ((𝟙_ C) ◁ f) ▷ (𝟙_ C)
    monoidal))

def sandwichProduct (P Q : C × Cᴹᵒᵖ) :
    (pureSandwich k C).obj P ⊗ (pureSandwich k C).obj Q ≅ (pureSandwich k C).obj (P ⊗ Q) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun M => (sandwichAssoc P Q M).symm) (by
    intro X Y f
    change (P.1 ◁ ((Q.1 ◁ f) ▷ Q.2.unmop)) ▷ P.2.unmop ≫ (sandwichAssoc P Q Y).inv =
      (sandwichAssoc P Q X).inv ≫ ((P.1 ⊗ Q.1) ◁ f) ▷ (Q.2.unmop ⊗ P.2.unmop)
    dsimp only [sandwichAssoc,Iso.trans,Iso.symm,whiskerRightIso]
    monoidal))

set_option backward.isDefEq.respectTransparency false in
private theorem comp_assoc_app (F G H : RightExactLinearFunctor k C C) (X : C) :
    (α_ F G H).hom.hom.app X = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ ≫ F.obj.map (𝟙 (G.obj.obj (H.obj.obj X))) = 𝟙 _
  simp
private theorem comp_left_app (F : RightExactLinearFunctor k C C) (X : C) :
    (λ_ F).hom.hom.app X = 𝟙 _ := by
  change (𝟙 (F.obj.obj X) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp
private theorem comp_right_app (F : RightExactLinearFunctor k C C) (X : C) :
    (ρ_ F).hom.hom.app X = 𝟙 _ := by
  change (F.obj.map (𝟙 X) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp

/-- Composition of the two sandwich functors has the tensor product of the pairs
as its labels. All coherence is inherited from the ordinary tensor category. -/
instance pureSandwichMonoidal : (pureSandwich k C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := sandwichUnit k C
    μIso := sandwichProduct k C
    μIso_hom_natural_left := fun {P Q} f R => by
      apply ObjectProperty.hom_ext
      ext M
      change (f.1 ▷ (sandwich R M) ⊗ₘ f.2.unmop) ≫ (sandwichAssoc Q R M).inv =
        (sandwichAssoc P R M).inv ≫ (((f.1 ▷ R.1) ▷ M) ⊗ₘ (R.2.unmop ◁ f.2.unmop))
      dsimp only [sandwich,sandwichAssoc,Iso.trans,Iso.symm,whiskerRightIso]
      rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def]
      monoidal
    μIso_hom_natural_right := fun {P Q} R f => by
      apply ObjectProperty.hom_ext
      ext M
      change (R.1 ◁ (f.1 ▷ M ⊗ₘ f.2.unmop)) ▷ R.2.unmop ≫ (sandwichAssoc R Q M).inv =
        (sandwichAssoc R P M).inv ≫ (((R.1 ◁ f.1) ▷ M) ⊗ₘ (f.2.unmop ▷ R.2.unmop))
      dsimp only [sandwichAssoc,Iso.trans,Iso.symm,whiskerRightIso]
      rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def]
      monoidal
    associativity := fun P Q R => by
      apply ObjectProperty.hom_ext
      ext M
      simp only [ObjectProperty.FullSubcategory.comp_hom,NatTrans.comp_app,comp_assoc_app]
      change (sandwichAssoc P Q (sandwich R M)).inv ≫ (sandwichAssoc (P ⊗ Q) R M).inv ≫
        ((α_ P.1 Q.1 R.1).hom ▷ M ⊗ₘ (α_ R.2.unmop Q.2.unmop P.2.unmop).inv) =
        𝟙 _ ≫ (P.1 ◁ (sandwichAssoc Q R M).inv) ▷ P.2.unmop ≫ (sandwichAssoc P (Q ⊗ R) M).inv
      dsimp only [sandwich,sandwichAssoc,Iso.trans,Iso.symm,whiskerRightIso]
      monoidal
    left_unitality := fun P => by
      apply ObjectProperty.hom_ext
      ext M
      rw [comp_left_app]
      change 𝟙 _ = ((λ_ _).inv ≫ (ρ_ _).inv) ≫ (sandwichAssoc (𝟙_ _) P M).inv ≫
        ((λ_ P.1).hom ▷ M ⊗ₘ (ρ_ P.2.unmop).hom)
      dsimp only [sandwich,sandwichAssoc,Iso.trans,Iso.symm,whiskerRightIso]
      monoidal
    right_unitality := fun P => by
      apply ObjectProperty.hom_ext
      ext M
      rw [comp_right_app]
      change 𝟙 _ = (P.1 ◁ ((λ_ M).inv ≫ (ρ_ _).inv)) ▷ P.2.unmop ≫ (sandwichAssoc P (𝟙_ _) M).inv ≫
        ((ρ_ P.1).hom ▷ M ⊗ₘ (λ_ P.2.unmop).hom)
      dsimp only [sandwich,sandwichAssoc,Iso.trans,Iso.symm,whiskerRightIso]
      monoidal }

@[simp] theorem pureSandwich_tensorator (P Q : C × Cᴹᵒᵖ) (X : C) :
    ((Functor.Monoidal.μIso (pureSandwich k C) P Q).hom.hom.app X) = (sandwichAssoc P Q X).inv := rfl

@[simp] theorem pureSandwich_unit (X : C) :
    ((Functor.Monoidal.εIso (pureSandwich k C)).hom.hom.app X) = (λ_ X).inv ≫ (ρ_ ((𝟙_ C) ⊗ X)).inv := rfl

@[simp] theorem pureSandwich_δ_app (P Q : C × Cᴹᵒᵖ) (M : C) :
    (Functor.OplaxMonoidal.δ (pureSandwich k C) P Q).hom.app M = (sandwichAssoc P Q M).hom := rfl

@[simp] theorem pureSandwich_ε_app (M : C) :
    (Functor.LaxMonoidal.ε (pureSandwich k C)).hom.app M = (λ_ M).inv ≫ (ρ_ ((𝟙_ C) ⊗ M)).inv := rfl

/-- The sandwich functor is additive and linear separately in both entries. -/
instance pureSandwich_leftAdditive (Y : Cᴹᵒᵖ) : (Prod.sectL C Y ⋙ pureSandwich k C).Additive where
  map_add := by
    intro P Q f g
    apply ObjectProperty.hom_ext
    ext M
    change ((f+g) ▷ M ⊗ₘ 𝟙 Y.unmop) = (f ▷ M ⊗ₘ 𝟙 Y.unmop) + (g ▷ M ⊗ₘ 𝟙 Y.unmop)
    simp

instance pureSandwich_leftLinear (Y : Cᴹᵒᵖ) : (Prod.sectL C Y ⋙ pureSandwich k C).Linear k where
  map_smul := by
    intro P Q f a
    apply ObjectProperty.hom_ext
    ext M
    change ((a • f) ▷ M ⊗ₘ 𝟙 Y.unmop) = a • (f ▷ M ⊗ₘ 𝟙 Y.unmop)
    simp

instance pureSandwich_rightAdditive (P : C) : (Prod.sectR P Cᴹᵒᵖ ⋙ pureSandwich k C).Additive where
  map_add := by
    intro Y Z f g
    apply ObjectProperty.hom_ext
    ext M
    change ((𝟙 P) ▷ M ⊗ₘ (f.unmop+g.unmop)) = ((𝟙 P) ▷ M ⊗ₘ f.unmop) + ((𝟙 P) ▷ M ⊗ₘ g.unmop)
    simp

instance pureSandwich_rightLinear (P : C) : (Prod.sectR P Cᴹᵒᵖ ⋙ pureSandwich k C).Linear k where
  map_smul := by
    intro Y Z f a
    apply ObjectProperty.hom_ext
    ext M
    change ((𝟙 P) ▷ M ⊗ₘ (a • f.unmop)) = a • ((𝟙 P) ▷ M ⊗ₘ f.unmop)
    simp

end CatLib.InternalHochschild
