/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:17:14 +08:00
-/
module

public import CatLib.Models.GradedVec.Inversion

/-! # Coherence for reversing a group grading -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Reverse
open CategoryTheory MonoidalCategory
universe u
variable {k G : Type u} [Field k] [Group G]
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "D" => Discrete G ⥤ ModuleCat k
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local notation "R" => reindexDiagram (Equiv.inv G)
abbrev invIndex (G : Type u) [Group G] := (Discrete.equivalence (Equiv.inv G)).functor
local notation "J" => invIndex G
set_option backward.isDefEq.respectTransparency false



theorem natural_left {X Y : D} (f : X ⟶ Y) (Z : D) :
    R Z ◁ Functor.whiskerLeft J f ≫ tensor Y Z =
      tensor X Z ≫ Functor.whiskerLeft J (f ▷ Z) := by
  apply homogeneousTensor_ext (R Z) (R X)
  intro a b x y
  change (tensor Y Z).app _ ((R Z ◁ (Functor.whiskerLeft J f)).app _ (pureTensor (R Z) (R X) rfl x y)) =
    (f ▷ Z).app _ ((tensor X Z).app _ (pureTensor (R Z) (R X) rfl x y))
  rw [whiskerLeft_pureTensor,tensor_apply,tensor_apply,whiskerRight_pureTensor]
  rfl

theorem natural_right (Z : D) {X Y : D} (f : X ⟶ Y) :
    Functor.whiskerLeft J f ▷ R Z ≫ tensor Z Y =
      tensor Z X ≫ Functor.whiskerLeft J (Z ◁ f) := by
  apply homogeneousTensor_ext (R X) (R Z)
  intro a b x y
  change (tensor Z Y).app _ (((Functor.whiskerLeft J f) ▷ R Z).app _ (pureTensor (R X) (R Z) rfl x y)) =
    (Z ◁ f).app _ ((tensor Z X).app _ (pureTensor (R X) (R Z) rfl x y))
  rw [whiskerRight_pureTensor,tensor_apply,tensor_apply,whiskerLeft_pureTensor]
  rfl

private theorem nested (X Y Z : D) {a b c s t g : G}
    (p : b*c=s) (q : b*c=t) (r : a*s=g) (l : a*t=g)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩) :
    pureTensor X (Y ⊗ Z) r x (pureTensor Y Z p y z) =
      pureTensor X (Y ⊗ Z) l x (pureTensor Y Z q y z) := by subst s; subst t; rfl

theorem assoc (X Y Z : D) :
    R Z ◁ tensor X Y ≫ tensor (X ⊗ Y) Z ≫
      Functor.whiskerLeft J (twistAssociator w X Y Z).hom =
    (twistAssociator w (R Z) (R Y) (R X)).inv ≫
      tensor Y Z ▷ R X ≫ tensor X (Y ⊗ Z) := by
  rw [← cancel_epi (twistAssociator w (R Z) (R Y) (R X)).hom,Iso.hom_inv_id_assoc]
  apply leftTriple_ext
  intro a b c x y z
  dsimp only
  simp only [NatTrans.comp_app,ModuleCat.comp_apply,whiskerRight_pureTensor,
    whiskerLeft_pureTensor,tensor_apply,twistAssociator_hom_pureTensor,Units.val_one,one_smul]
  change (twistAssociator w X Y Z).hom.app _ _ = _
  rw [twistAssociator_hom_pureTensor,Units.val_one,one_smul]
  apply nested

private theorem unitComparison {C : Type*} [Category* C] {X Y Z : C} (p : X ≅ Y) (q : Z ≅ Y)
    (i : X ⟶ Z) (h : p.inv ≫ i = q.inv) : p.hom = i ≫ q.hom := by
  rw [p.inv_comp_eq.mp h, Category.assoc, q.inv_hom_id, Category.comp_id]

theorem right_unit (X : D) :
    (twistLeftUnitor w (R X)).hom =
    (unit).hom ▷ R X ≫ tensor X (𝟙_ _) ≫
      Functor.whiskerLeft (Discrete.equivalence (Equiv.inv G)).functor (twistRightUnitor w X).hom := by
  rw [← Category.assoc]
  apply unitComparison _ (Functor.isoWhiskerLeft (Discrete.equivalence (Equiv.inv G)).functor (twistRightUnitor w X))
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext x
  change (tensor X (𝟙_ _)).app ⟨g⟩ (((unit).hom ▷ R X).app ⟨g⟩
    ((twistLeftUnitor _ (R X)).inv.app ⟨g⟩ x)) = (twistRightUnitor w X).inv.app ⟨g⁻¹⟩ x
  rw [twistLeftUnitor_inv_vector _ _ rfl, map_smul, map_smul, whiskerRight_pureTensor,
    unit_vector, tensor_apply, twistRightUnitor_inv_vector w X inv_one]
  simp

theorem left_unit (X : D) :
    (twistRightUnitor w (R X)).hom =
    R X ◁ (unit).hom ≫ tensor (𝟙_ _) X ≫
      Functor.whiskerLeft (Discrete.equivalence (Equiv.inv G)).functor (twistLeftUnitor w X).hom := by
  rw [← Category.assoc]
  apply unitComparison _ (Functor.isoWhiskerLeft (Discrete.equivalence (Equiv.inv G)).functor (twistLeftUnitor w X))
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext x
  change (tensor (𝟙_ _) X).app ⟨g⟩ ((R X ◁ (unit).hom).app ⟨g⟩
    ((twistRightUnitor _ (R X)).inv.app ⟨g⟩ x)) = (twistLeftUnitor w X).inv.app ⟨g⁻¹⟩ x
  rw [twistRightUnitor_inv_vector _ _ rfl, map_smul, map_smul, whiskerLeft_pureTensor,
    unit_vector, tensor_apply, twistLeftUnitor_inv_vector w X inv_one]
  simp

end CatLib.GradedVec.Reverse
