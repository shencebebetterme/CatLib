/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:19:15 +08:00
-/
module

public import CatLib.Models.GradedVec.PushforwardTensor
public import CatLib.Models.GradedVec.PushforwardUnit
public import CatLib.Models.GradedVec.Twist.Reindex

/-! # Strong monoidal pushforward for pulled-back associators

The comparison on two or three homogeneous vectors uses their original
degrees before applying f. The two resulting associator scalars agree
because the source associator is pulled back from the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Pushforward
open CategoryTheory MonoidalCategory
universe u
variable {k G H : Type u} [Field k] [Group G] [Group H] (f : G →* H)
local notation "D" I => Discrete I ⥤ ModuleCat k
set_option quotPrecheck false in
local notation "P" => (diagram (k := k) f).obj
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive

local instance (Γ : Type u) [Group Γ] : MonoidalCategoryStruct (D Γ) :=
  (diagramConvolution k Γ).toMonoidalCategoryStruct

theorem natural_left {X Y : D G} (t : X ⟶ Y) (Z : D G) :
    (diagram f).map t ▷ P Z ≫ tensorHom f Y Z = tensorHom f X Z ≫ (diagram f).map (t ▷ Z) := by
  apply tensor_ext f X Z
  intro a b x y
  dsimp only
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
    map_inj, tensorHom_pure]

theorem natural_right (Z : D G) {X Y : D G} (t : X ⟶ Y) :
    P Z ◁ (diagram f).map t ≫ tensorHom f Z Y = tensorHom f Z X ≫ (diagram f).map (Z ◁ t) := by
  apply tensor_ext f Z X
  intro a b x y
  dsimp only
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, whiskerLeft_pureTensor,
    map_inj, tensorHom_pure]

/-- The intermediate degree of the original pure tensor is immaterial. -/
theorem inj_pure_congr (X Y : D G) {a b s t : G} {h : H} (p : a*b=s) (q : a*b=t)
    (hp : f s=h) (hq : f t=h) (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) :
    inj f (X ⊗ Y) hp (pureTensor X Y p x y) = inj f (X ⊗ Y) hq (pureTensor X Y q x y) := by
  subst s; subst t; rfl

variable (ω : H → H → H → kˣ)
local notation "η" => (fun a b c => ω (f a) (f b) (f c))

section
attribute [local irreducible] diagram

theorem associativity (X Y Z : D G) :
    tensorHom f X Y ▷ P Z ≫ tensorHom f (X ⊗ Y) Z ≫ (diagram f).map (twistAssociator η X Y Z).hom =
    (twistAssociator ω (P X) (P Y) (P Z)).hom ≫ P X ◁ tensorHom f Y Z ≫ tensorHom f X (Y ⊗ Z) := by
  apply (cancel_epi (whiskerRightIso (tensorIso f X Y).symm (P Z)).hom).mp
  apply tensor_ext f (X ⊗ Y) Z
  intro g d v z
  dsimp only
  induction v using convolution_induction X Y g with
  | zero => simp
  | add _ _ h h' => simp_all only [map_add, pureTensor_add_left]
  | pure a b p x y =>
    subst g
    simp only [whiskerRightIso_hom, Iso.symm_hom, tensorIso, NatTrans.comp_app, ModuleCat.comp_apply,
      whiskerRight_pureTensor, whiskerLeft_pureTensor, tensorInv_pure, tensorHom_pure, map_inj,
      twistAssociator_hom_pureTensor, map_smul]
    congr 1
    apply inj_pure_congr

end

private theorem unitComparison {C : Type*} [Category* C] {X Y Z : C} (p : X ≅ Y) (q : Z ≅ Y)
    (i : X ⟶ Z) (h : p.inv ≫ i = q.inv) : p.hom = i ≫ q.hom := by
  rw [p.inv_comp_eq.mp h, Category.assoc, q.inv_hom_id, Category.comp_id]

theorem left_unit (X : D G) : (twistLeftUnitor ω (P X)).hom =
    (unitIso f).hom ▷ P X ≫ tensorHom f (𝟙_ _) X ≫ (diagram f).map (twistLeftUnitor η X).hom := by
  rw [← Category.assoc]
  apply unitComparison _ ((diagram f).mapIso (twistLeftUnitor η X))
  apply NatTrans.ext
  funext ⟨h⟩
  apply ModuleCat.hom_ext
  ext v
  change (tensorHom f _ X).app _ (((unitIso f).hom ▷ P X).app _ ((twistLeftUnitor ω (P X)).inv.app _ v)) =
    ((diagram f).map (twistLeftUnitor η X).inv).app _ v
  induction v using induction f X h with
  | zero => simp
  | add _ _ ih ih' => simp_all
  | single a p x =>
    subst h
    rw [twistLeftUnitor_inv_vector ω _ rfl, map_smul, map_smul, whiskerRight_pureTensor,
      unitIso_vector, tensorHom_pure, map_inj, twistLeftUnitor_inv_vector η _ rfl, map_smul]
    simp only [map_one]
    congr 1
    apply inj_pure_congr

theorem right_unit (X : D G) : (twistRightUnitor ω (P X)).hom =
    P X ◁ (unitIso f).hom ≫ tensorHom f X (𝟙_ _) ≫ (diagram f).map (twistRightUnitor η X).hom := by
  rw [← Category.assoc]
  apply unitComparison _ ((diagram f).mapIso (twistRightUnitor η X))
  apply NatTrans.ext
  funext ⟨h⟩
  apply ModuleCat.hom_ext
  ext v
  change (tensorHom f X _).app _ ((P X ◁ (unitIso f).hom).app _ ((twistRightUnitor ω (P X)).inv.app _ v)) =
    ((diagram f).map (twistRightUnitor η X).inv).app _ v
  induction v using induction f X h with
  | zero => simp
  | add _ _ ih ih' => simp_all
  | single a p x =>
    subst h
    rw [twistRightUnitor_inv_vector ω _ rfl, map_smul, map_smul, whiskerLeft_pureTensor,
      unitIso_vector, tensorHom_pure, map_inj, twistRightUnitor_inv_vector η _ rfl, map_smul]
    simp only [map_one]
    congr 1
    apply inj_pure_congr

/-- Pushforward of twisted graded spaces with a pulled-back associator. -/
abbrev twisted (hω : IsAssociatorCocycle ω) : TwistedGradedVec η (hω.comap f) ⥤ TwistedGradedVec ω hω :=
  functor f

instance (hω : IsAssociatorCocycle ω) : (twisted f ω hω).Additive :=
  inferInstanceAs (functor (k := k) f).Additive

instance (hω : IsAssociatorCocycle ω) : (twisted f ω hω).Linear k :=
  inferInstanceAs ((functor (k := k) f).Linear k)

instance (hω : IsAssociatorCocycle ω) : (twisted f ω hω).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := ObjectProperty.isoMk _ (unitIso f)
  μIso X Y := ObjectProperty.isoMk _ (tensorIso f X.obj Y.obj)
  μIso_hom_natural_left := fun t Z => ObjectProperty.hom_ext _ (natural_left f t.hom Z.obj)
  μIso_hom_natural_right := fun Z t => ObjectProperty.hom_ext _ (natural_right f Z.obj t.hom)
  associativity := fun X Y Z => ObjectProperty.hom_ext _ (associativity f ω X.obj Y.obj Z.obj)
  left_unitality := fun X => ObjectProperty.hom_ext _ (left_unit f ω X.obj)
  right_unitality := fun X => ObjectProperty.hom_ext _ (right_unit f ω X.obj) }

end CatLib.GradedVec.Pushforward
