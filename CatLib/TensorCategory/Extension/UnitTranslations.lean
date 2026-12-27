/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:56:01 +08:00
-/
module

public import CatLib.TensorCategory.Extension.BalancedPentagon
public import CatLib.CategoryTheory.Monoidal.ReassociationFunctor

/-!
# Evaluating balanced translations at the tensor unit

On a monoidal category, a pair of outer translations with compatible
balancing is determined on both sides by the left translate of the unit.
The two comparison isomorphisms recover the outer lineators and balancing.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.BalancedMove
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {H : Type*} [Category* H] [MonoidalCategory H]
    (d : (ofMonoidal H).BalancedMove)
    [∀ X Y, IsIso (d.l X Y)] [∀ X Y, IsIso (d.b X Y)]
    {J : H} (v : d.L.obj (𝟙_ H) ≅ J)

/-- The left translation is left tensoring by its value at the unit. -/
def leftIso (X : H) : d.L.obj X ≅ J ⊗ X :=
  d.L.mapIso (λ_ X).symm ≪≫ asIso (d.l (𝟙_ H) X) ≪≫ whiskerRightIso v X

/-- The same object realizes the right translation, by balancing at the unit. -/
def rightIso (X : H) : d.R.obj X ≅ X ⊗ J :=
  (ρ_ (d.R.obj X)).symm ≪≫ asIso (d.b X (𝟙_ H)) ≪≫ whiskerLeftIso X v

omit [∀ X Y, IsIso (d.b X Y)] in
@[reassoc] theorem leftIso_natural {X Y : H} (f : X ⟶ Y) :
    d.L.map f ≫ (d.leftIso v Y).hom = (d.leftIso v X).hom ≫ J ◁ f := by
  have h : d.l (𝟙_ H) X ≫ d.L.obj (𝟙_ H) ◁ f = d.L.map ((𝟙_ H) ◁ f) ≫ d.l (𝟙_ H) Y := by
    simpa only [ofMonoidal,TensorReassociation.left,id_tensorHom] using d.l_second (𝟙_ H) f
  change _ ≫ d.L.map (λ_ Y).inv ≫ d.l _ Y ≫ v.hom ▷ Y =
    (d.L.map (λ_ X).inv ≫ d.l _ X ≫ v.hom ▷ X) ≫ _
  rw [← d.L.map_comp_assoc,leftUnitor_inv_naturality,d.L.map_comp,Category.assoc,
    ← reassoc_of% h,whisker_exchange,Category.assoc,Category.assoc]

omit [∀ X Y, IsIso (d.l X Y)] in
@[reassoc] theorem rightIso_natural {X Y : H} (f : X ⟶ Y) :
    d.R.map f ≫ (d.rightIso v Y).hom = (d.rightIso v X).hom ≫ f ▷ J := by
  have h : d.b X (𝟙_ H) ≫ f ▷ d.L.obj (𝟙_ H) = d.R.map f ▷ (𝟙_ H) ≫ d.b Y (𝟙_ H) := by
    simpa only [ofMonoidal,TensorReassociation.right,tensorHom_id] using d.b_first f (𝟙_ H)
  change _ ≫ (ρ_ _).inv ≫ d.b Y _ ≫ Y ◁ v.hom =
    ((ρ_ _).inv ≫ d.b X _ ≫ X ◁ v.hom) ≫ _
  rw [rightUnitor_inv_naturality_assoc,← reassoc_of% h,Category.assoc,Category.assoc,whisker_exchange]

omit [∀ X Y, IsIso (d.b X Y)] in
@[reassoc] theorem leftIso_tensor (X Y : H) :
    d.l X Y ≫ (d.leftIso v X).hom ▷ Y ≫ (α_ J X Y).hom = (d.leftIso v (X ⊗ Y)).hom := by
  let U := 𝟙_ H
  have n : d.l X Y ≫ d.L.map (λ_ X).inv ▷ Y = d.L.map ((λ_ X).inv ▷ Y) ≫ d.l (U ⊗ X) Y := by
    simpa only [ofMonoidal,TensorReassociation.right,tensorHom_id] using d.l_first (λ_ X).inv Y
  have a : d.l (U ⊗ X) Y ≫ d.l U X ▷ Y ≫ (α_ (d.L.obj U) X Y).hom =
      d.L.map (α_ U X Y).hom ≫ d.l U (X ⊗ Y) := by
    simpa only [ofMonoidal,TensorReassociation.right,tensorHom_id] using d.left U X Y
  change _ ≫ (d.L.map (λ_ X).inv ≫ d.l U X ≫ v.hom ▷ X) ▷ Y ≫ _ =
    d.L.map (λ_ (X ⊗ Y)).inv ≫ d.l U (X ⊗ Y) ≫ v.hom ▷ (X ⊗ Y)
  rw [comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,
    associator_naturality_left,reassoc_of% n,reassoc_of% a,leftUnitor_tensor_inv,
    d.L.map_comp,Category.assoc]

@[reassoc] theorem balance_tensor (X Y : H) :
    d.b X Y ≫ X ◁ (d.leftIso v Y).hom =
      (d.rightIso v X).hom ▷ Y ≫ (α_ X J Y).hom := by
  let U := 𝟙_ H
  have n : d.b X Y ≫ X ◁ d.L.map (λ_ Y).inv =
      d.R.obj X ◁ (λ_ Y).inv ≫ d.b X (U ⊗ Y) := by
    simpa only [ofMonoidal,TensorReassociation.left,id_tensorHom] using d.b_second X (λ_ Y).inv
  have a : d.b X U ▷ Y ≫ (α_ X (d.L.obj U) Y).hom =
      (α_ (d.R.obj X) U Y).hom ≫ d.b X (U ⊗ Y) ≫ X ◁ d.l U Y := by
    simpa only [ofMonoidal,TensorReassociation.right,TensorReassociation.left,id_tensorHom,tensorHom_id] using d.balance₁ X U Y
  change _ ≫ X ◁ (d.L.map (λ_ Y).inv ≫ d.l U Y ≫ v.hom ▷ Y) =
    ((ρ_ _).inv ≫ d.b X U ≫ X ◁ v.hom) ▷ Y ≫ _
  rw [whiskerLeft_comp,whiskerLeft_comp,reassoc_of% n,comp_whiskerRight,comp_whiskerRight,
    Category.assoc,Category.assoc,associator_naturality_middle,reassoc_of% a,
    triangle_assoc_comp_right_inv_assoc]

omit [∀ X Y, IsIso (d.l X Y)] in
@[reassoc] theorem rightIso_tensor (X Y : H) :
    d.r X Y ≫ (d.rightIso v (X ⊗ Y)).hom ≫ (α_ X Y J).hom = X ◁ (d.rightIso v Y).hom := by
  let U := 𝟙_ H
  have a : d.r X Y ▷ U ≫ d.b (X ⊗ Y) U ≫ (α_ X Y (d.L.obj U)).hom =
      (α_ X (d.R.obj Y) U).hom ≫ X ◁ d.b Y U := by
    simpa only [ofMonoidal,TensorReassociation.right,TensorReassociation.left,id_tensorHom,tensorHom_id] using d.balance₂ X Y U
  change _ ≫ ((ρ_ _).inv ≫ d.b (X ⊗ Y) U ≫ (X ⊗ Y) ◁ v.hom) ≫ _ =
    X ◁ ((ρ_ _).inv ≫ d.b Y U ≫ Y ◁ v.hom)
  rw [Category.assoc,Category.assoc,associator_naturality_right,rightUnitor_inv_naturality_assoc,
    reassoc_of% a,rightUnitor_tensor_inv,Category.assoc,Iso.inv_hom_id_assoc,
    whiskerLeft_comp,whiskerLeft_comp]

end CatLib.TensorReassociation.BalancedMove
