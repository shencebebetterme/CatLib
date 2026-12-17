/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:45:04 +08:00
-/
module

public import CatLib.Models.GradedVec.Reindex

/-! # Tensor equivalence under relabeling of a grading group

For a group isomorphism e : G ≃* H, pullback is a k-linear tensor equivalence
Vec_H^ω ≃⊗ Vec_G^{e*ω}. Its tensorator identifies the same homogeneous tensors
on the two sides.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory
universe u
variable {G H k : Type u} [Group G] [Group H] [Field k]
namespace GradedVec
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "D" => Discrete H ⥤ ModuleCat k
variable (e : G ≃* H) (ω : H → H → H → kˣ)
local notation "R" => reindexDiagram e.toEquiv

theorem reindexTensor_natural_left {X Y : D} (f : X ⟶ Y) (Z : D) :
    Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor f ▷ R Z ≫ reindexTensorHom e Y Z =
      reindexTensorHom e X Z ≫ Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor (f ▷ Z) := by
  apply homogeneousTensor_ext (R X) (R Z)
  intro a b x y
  change (reindexTensorHom e Y Z).app _ (((Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor f) ▷ R Z).app _ (pureTensor (R X) (R Z) rfl x y)) =
    (f ▷ Z).app _ ((reindexTensorHom e X Z).app _ (pureTensor (R X) (R Z) rfl x y))
  rw [whiskerRight_pureTensor, reindexTensorHom_pure, reindexTensorHom_pure, whiskerRight_pureTensor]
  rfl

theorem reindexTensor_natural_right (Z : D) {X Y : D} (f : X ⟶ Y) :
    R Z ◁ Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor f ≫ reindexTensorHom e Z Y =
      reindexTensorHom e Z X ≫ Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor (Z ◁ f) := by
  apply homogeneousTensor_ext (R Z) (R X)
  intro a b x y
  change (reindexTensorHom e Z Y).app _ ((R Z ◁ (Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor f)).app _ (pureTensor (R Z) (R X) rfl x y)) =
    (Z ◁ f).app _ ((reindexTensorHom e Z X).app _ (pureTensor (R Z) (R X) rfl x y))
  rw [whiskerLeft_pureTensor, reindexTensorHom_pure, reindexTensorHom_pure, whiskerLeft_pureTensor]
  rfl

private theorem pureTensor_reassociate_degree (X Y Z : D) {a b c s t g : H}
    (p : b*c = s) (q : b*c = t) (h : a*s = g) (h' : a*t = g)
    (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩) (z : Z.obj ⟨c⟩) :
    pureTensor X (Y ⊗ Z) h x (pureTensor Y Z p y z) =
      pureTensor X (Y ⊗ Z) h' x (pureTensor Y Z q y z) := by subst s; subst t; rfl

theorem reindexTensor_assoc (X Y Z : D) :
    reindexTensorHom e X Y ▷ R Z ≫ reindexTensorHom e (X ⊗ Y) Z ≫
      Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor (twistAssociator ω X Y Z).hom =
    (twistAssociator (fun a b c => ω (e a) (e b) (e c)) (R X) (R Y) (R Z)).hom ≫
      R X ◁ reindexTensorHom e Y Z ≫ reindexTensorHom e X (Y ⊗ Z) := by
  apply leftTriple_ext
  intro a b c x y z
  dsimp only
  simp only [NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
    whiskerLeft_pureTensor, reindexTensorHom_pure, twistAssociator_hom_pureTensor, map_smul]
  change (twistAssociator ω X Y Z).hom.app ⟨e (a*b*c)⟩ _ = _
  rw [twistAssociator_hom_pureTensor]
  congr 1
  apply pureTensor_reassociate_degree

/-- The inverse twisted unitor sends x_g to ω(1,1,g) times 1 ⊗ x_g. -/
theorem twistLeftUnitor_inv_vector (X : D) {a : H} (p : a = 1) (g : H) (x : X.obj ⟨g⟩) :
    (twistLeftUnitor ω X).inv.app ⟨g⟩ x = (ω 1 1 g : k) •
      pureTensor (𝟙_ (D)) X (p ▸ one_mul g) (unitVector p) x := by
  change (λ_ X).inv.app ⟨g⟩ ((↑(((ω 1 1 g)⁻¹)⁻¹) : k) • x) = _
  rw [inv_inv, map_smul, convolutionLeftUnitor_inv_apply X p]

/-- The inverse right unitor sends x_g to ω(g,1,1)⁻¹ times x_g ⊗ 1. -/
theorem twistRightUnitor_inv_vector (X : D) {a : H} (p : a = 1) (g : H) (x : X.obj ⟨g⟩) :
    (twistRightUnitor ω X).inv.app ⟨g⟩ x = (↑((ω g 1 1)⁻¹) : k) •
      pureTensor X (𝟙_ (D)) (p ▸ mul_one g) x (unitVector p) := by
  change (ρ_ X).inv.app ⟨g⟩ ((↑((ω g 1 1)⁻¹) : k) • x) = _
  rw [map_smul, convolutionRightUnitor_inv_apply X p]

private theorem unitComparison {C : Type*} [Category* C] {X Y Z : C} (p : X ≅ Y) (q : Z ≅ Y)
    (i : X ⟶ Z) (h : p.inv ≫ i = q.inv) : p.hom = i ≫ q.hom := by
  rw [p.inv_comp_eq.mp h, Category.assoc, q.inv_hom_id, Category.comp_id]

theorem reindexTensor_left (X : D) :
    (twistLeftUnitor (fun a b c => ω (e a) (e b) (e c)) (R X)).hom =
    (reindexUnitIso e).hom ▷ R X ≫ reindexTensorHom e (𝟙_ _) X ≫
      Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor (twistLeftUnitor ω X).hom := by
  rw [← Category.assoc]
  apply unitComparison _ (Functor.isoWhiskerLeft (Discrete.equivalence e.toEquiv).functor (twistLeftUnitor ω X))
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext x
  change (reindexTensorHom e (𝟙_ _) X).app ⟨g⟩ (((reindexUnitIso e).hom ▷ R X).app ⟨g⟩
    ((twistLeftUnitor _ (R X)).inv.app ⟨g⟩ x)) = (twistLeftUnitor ω X).inv.app ⟨e g⟩ x
  rw [twistLeftUnitor_inv_vector _ _ rfl, map_smul, map_smul, whiskerRight_pureTensor,
    reindexUnitIso_vector, reindexTensorHom_pure, twistLeftUnitor_inv_vector ω X e.map_one]
  simp

theorem reindexTensor_right (X : D) :
    (twistRightUnitor (fun a b c => ω (e a) (e b) (e c)) (R X)).hom =
    R X ◁ (reindexUnitIso e).hom ≫ reindexTensorHom e X (𝟙_ _) ≫
      Functor.whiskerLeft (Discrete.equivalence e.toEquiv).functor (twistRightUnitor ω X).hom := by
  rw [← Category.assoc]
  apply unitComparison _ (Functor.isoWhiskerLeft (Discrete.equivalence e.toEquiv).functor (twistRightUnitor ω X))
  apply NatTrans.ext
  funext ⟨g⟩
  apply ModuleCat.hom_ext
  ext x
  change (reindexTensorHom e X (𝟙_ _)).app ⟨g⟩ ((R X ◁ (reindexUnitIso e).hom).app ⟨g⟩
    ((twistRightUnitor _ (R X)).inv.app ⟨g⟩ x)) = (twistRightUnitor ω X).inv.app ⟨e g⟩ x
  rw [twistRightUnitor_inv_vector _ _ rfl, map_smul, map_smul, whiskerLeft_pureTensor,
    reindexUnitIso_vector, reindexTensorHom_pure, twistRightUnitor_inv_vector ω X e.map_one]
  simp

end GradedVec
namespace TwistedGradedVec
open GradedVec
variable (e : G ≃* H) {ω : H → H → H → kˣ} (hω : IsAssociatorCocycle ω)
set_option backward.isDefEq.respectTransparency false
local notation "V" => TwistedGradedVec ω hω
local notation "W" => TwistedGradedVec (k := k) (G := G)
  (fun a b c => ω (e.toMonoidHom a) (e.toMonoidHom b) (e.toMonoidHom c)) (hω.comap e.toMonoidHom)

/-- Pullback along e : G ≃* H carries Vec_H^ω to Vec_G^{e*ω}. -/
def regrade : V ≌ W := reindex e.toEquiv

instance : (regrade e hω).functor.Linear k := reindexLinear (k := k) e.toEquiv

/-- The unit comparison for relabeling sends 1 in the degree-one line to 1. -/
def regradeUnit : 𝟙_ W ≅ (regrade e hω).functor.obj (𝟙_ V) :=
  ObjectProperty.isoMk (IsFinite k G) (reindexUnitIso e)

/-- The tensor comparison carries the pure tensor in degrees a,b to the one in degrees e(a),e(b). -/
def regradeTensor (X Y : V) : (regrade e hω).functor.obj X ⊗ (regrade e hω).functor.obj Y ≅
    (regrade e hω).functor.obj (X ⊗ Y) :=
  ObjectProperty.isoMk (IsFinite k G) (reindexTensorIso e X.obj Y.obj)

/-- Relabeling is strong monoidal for the pulled-back associator e*ω(a,b,c) = ω(ea,eb,ec). -/
instance regradeMonoidal : (regrade e hω).functor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := regradeUnit e hω
  μIso := regradeTensor e hω
  μIso_hom_natural_left := by
    intro X Y f Z
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact reindexTensor_natural_left e f.hom Z.obj
  μIso_hom_natural_right := by
    intro X Y Z f
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact reindexTensor_natural_right e Z.obj f.hom
  associativity := by
    intro X Y Z
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact reindexTensor_assoc e ω X.obj Y.obj Z.obj
  left_unitality := by
    intro X
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact reindexTensor_left e ω X.obj
  right_unitality := by
    intro X
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact reindexTensor_right e ω X.obj }

/-- The pullback of the line in degree e(a) is isomorphic to the line in degree a. -/
def regradeLine (a : G) : (regrade e hω).functor.obj (line k (e a)) ≅ line k a := by
  apply ObjectProperty.isoMk
  apply Discrete.natIso
  rintro ⟨b⟩
  by_cases h : a = b
  · subst b
    exact lineSelf k (e a) ≪≫ (lineSelf k a).symm
  · let := line_off (k := k) (e.injective.ne h)
    let := line_off (k := k) h
    exact (LinearEquiv.ofSubsingleton (R := k) ((eval k (e b)).obj (line k (e a)))
      ((eval k b).obj (line k a))).toModuleIso

end TwistedGradedVec
end CatLib
