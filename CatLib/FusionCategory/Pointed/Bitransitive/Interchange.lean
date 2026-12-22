/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:54:34 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braiding
public import CatLib.Models.GradedVec.Twist.Reindex

/-! # The flip on graded objects with commuting supports -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Interchange
open CategoryTheory MonoidalCategory
open scoped Classical
universe u
variable {k Γ : Type u} [Field k] [Group Γ]
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "D" => Discrete Γ ⥤ ModuleCat k
local notation "w" => (fun _ _ _ : Γ => (1 : kˣ))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

def Compatible (X Y : D) : Prop :=
  ∀ (a b : Γ) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩), x ≠ 0 → y ≠ 0 → a*b=b*a

def flip (X Y : D) : X ⊗ Y ⟶ Y ⊗ X :=
  Discrete.natTrans fun ⟨g⟩ => convolutionDesc X Y fun a b p =>
    if h : a*b=b*a then (β_ (X.obj ⟨a⟩) (Y.obj ⟨b⟩)).hom ≫
      convolutionι Y X b a g (h.symm.trans p) else 0

variable {X Y Z : Discrete Γ ⥤ ModuleCat k}

theorem flip_pure {a b g : Γ} (p : a*b=g) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩)
    (e : a*b=b*a) : (flip X Y).app ⟨g⟩ (pureTensor X Y p x y) =
      pureTensor Y X (e.symm.trans p) y x := by
  change convolutionDesc X Y _ _ = _
  rw [desc_pure,dite_eq_left e]
  rfl

theorem flip_zero {a b g : Γ} (p : a*b=g) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩)
    (e : a*b≠b*a) : (flip X Y).app ⟨g⟩ (pureTensor X Y p x y) = 0 := by
  change convolutionDesc X Y _ _ = _
  rw [desc_pure,dite_eq_right e]
  rfl

theorem Compatible.symm (h : Compatible X Y) : Compatible Y X :=
  fun b a y x ny nx => (h a b x y nx ny).symm

theorem twice (h : Compatible X Y) : flip X Y ≫ flip Y X = 𝟙 _ := by
  apply homogeneousTensor_ext
  intro a b x y
  by_cases nx : x = 0
  · simp [nx]
  by_cases ny : y = 0
  · simp [ny]
  have e := h a b x y nx ny
  rw [NatTrans.comp_app,ModuleCat.comp_apply,flip_pure _ _ _ e,flip_pure _ _ _ e.symm]
  rfl

def swap (h : Compatible X Y) : X ⊗ Y ≅ Y ⊗ X :=
  ⟨flip X Y,flip Y X,twice h,twice h.symm⟩

theorem natural_left (f : X ⟶ Y) (Z : D) :
    f ▷ Z ≫ flip Y Z = flip X Z ≫ Z ◁ f := by
  apply homogeneousTensor_ext
  intro a b x y
  rw [NatTrans.comp_app,ModuleCat.comp_apply,whiskerRight_pureTensor,
    NatTrans.comp_app,ModuleCat.comp_apply]
  by_cases e : a*b=b*a
  · rw [flip_pure _ _ _ e,flip_pure _ _ _ e,whiskerLeft_pureTensor]
  rw [flip_zero _ _ _ e,flip_zero _ _ _ e,map_zero]

theorem natural_right (X : D) (f : Y ⟶ Z) :
    X ◁ f ≫ flip X Z = flip X Y ≫ f ▷ X := by
  apply homogeneousTensor_ext
  intro a b x y
  rw [NatTrans.comp_app,ModuleCat.comp_apply,whiskerLeft_pureTensor,
    NatTrans.comp_app,ModuleCat.comp_apply]
  by_cases e : a*b=b*a
  · rw [flip_pure _ _ _ e,flip_pure _ _ _ e,whiskerRight_pureTensor]
  rw [flip_zero _ _ _ e,flip_zero _ _ _ e,map_zero]

private theorem nested_right (X Y Z : D) {a b c s t g : Γ}
    (p : b*c=s) (q : b*c=t) (r : a*s=g) (l : a*t=g)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩) :
    pureTensor X (Y ⊗ Z) r x (pureTensor Y Z p y z) =
      pureTensor X (Y ⊗ Z) l x (pureTensor Y Z q y z) := by subst s; subst t; rfl

private theorem nested_left (X Y Z : D) {a b c s t g : Γ}
    (p : a*b=s) (q : a*b=t) (r : s*c=g) (l : t*c=g)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩) :
    pureTensor (X ⊗ Y) Z r (pureTensor X Y p x y) z =
      pureTensor (X ⊗ Y) Z l (pureTensor X Y q x y) z := by subst s; subst t; rfl

theorem hexagon (p : Compatible X Y) (q : Compatible X Z) :
    (twistAssociator w X Y Z).hom ≫ flip X (Y ⊗ Z) ≫ (twistAssociator w Y Z X).hom =
      flip X Y ▷ Z ≫ (twistAssociator w Y X Z).hom ≫ Y ◁ flip X Z := by
  apply leftTriple_ext
  intro a b c x y z
  by_cases nx : x = 0
  · simp [nx]
  by_cases ny : y = 0
  · simp [ny]
  by_cases nz : z = 0
  · simp [nz]
  have ab := p a b x y nx ny
  have ac := q a c x z nx nz
  have abc : a*(b*c)=b*c*a := by rw [← mul_assoc,ab,mul_assoc,ac,mul_assoc]
  simp only [NatTrans.comp_app,ModuleCat.comp_apply,twistAssociator_hom_pureTensor,
    Units.val_one,one_smul,whiskerRight_pureTensor]
  rw [flip_pure _ _ _ abc,twistAssociator_hom_pureTensor,flip_pure _ _ _ ab,
    twistAssociator_hom_pureTensor,Units.val_one,one_smul,one_smul,whiskerLeft_pureTensor,flip_pure _ _ _ ac]
  apply nested_right

theorem reverse (p : Compatible X Z) (q : Compatible Y Z) :
    (twistAssociator w X Y Z).inv ≫ flip (X ⊗ Y) Z ≫ (twistAssociator w Z X Y).inv =
      X ◁ flip Y Z ≫ (twistAssociator w X Z Y).inv ≫ flip X Z ▷ Y := by
  apply (cancel_epi (α_ X Y Z).hom).mp
  apply leftTriple_ext
  intro a b c x y z
  by_cases nx : x = 0
  · simp [nx]
  by_cases ny : y = 0
  · simp [ny]
  by_cases nz : z = 0
  · simp [nz]
  have ac := p a c x z nx nz
  have bc := q b c y z ny nz
  have abc : a*b*c=c*(a*b) := by rw [mul_assoc,bc,← mul_assoc,ac,mul_assoc]
  simp only [NatTrans.comp_app,ModuleCat.comp_apply,associator_hom_pureTensor,
    twistAssociator_inv_pureTensor,inv_one,Units.val_one,one_smul,
    whiskerLeft_pureTensor]
  rw [flip_pure _ _ _ abc,twistAssociator_inv_pureTensor,flip_pure _ _ _ bc,
    twistAssociator_inv_pureTensor,inv_one,Units.val_one,one_smul,one_smul,whiskerRight_pureTensor,
    flip_pure _ _ _ ac]
  apply nested_left

theorem left_unit (X : D) : flip (𝟙_ D) X =
    (twistLeftUnitor w X).hom ≫ (twistRightUnitor w X).inv := by
  apply (cancel_epi (twistLeftUnitor w X).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext x
  change (flip _ _).app ⟨g⟩ ((twistLeftUnitor w X).inv.app ⟨g⟩ x) = _
  rw [twistLeftUnitor_inv_vector _ _ rfl,Units.val_one,one_smul,
    flip_pure _ _ _ (by simp),twistRightUnitor_inv_vector _ _ rfl,inv_one,Units.val_one,one_smul]

theorem right_unit (X : D) : flip X (𝟙_ D) =
    (twistRightUnitor w X).hom ≫ (twistLeftUnitor w X).inv := by
  apply (cancel_epi (twistRightUnitor w X).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext x
  change (flip _ _).app ⟨g⟩ ((twistRightUnitor w X).inv.app ⟨g⟩ x) = _
  rw [twistRightUnitor_inv_vector _ _ rfl,inv_one,Units.val_one,one_smul,
    flip_pure _ _ _ (by simp),twistLeftUnitor_inv_vector _ _ rfl,Units.val_one,one_smul]

end CatLib.GradedVec.Interchange
