/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:00:51 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCoboundary
public import CatLib.Models.GradedVec.Twist

/-! # Change of cocycle on graded vector spaces

When `ω = η · δj`, the identity on graded spaces is a tensor equivalence
from `Vec_G^ω` to `Vec_G^η`. Its tensorator acts on
`x_a ⊗ y_b` by `j(a,b)`. The scalar on the unit object is `j(1,1)⁻¹`.
See EGNO, *Tensor Categories*, §2.6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
universe u
namespace GradedVec
variable {k G : Type u} [CommRing k] [Group G]
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "D" => Discrete G ⥤ ModuleCat k

/-- Maps out of convolution agree if they agree on every homogeneous `x_a ⊗ y_b`. -/
theorem homogeneousTensor_ext (X Y : D) {V : D} {f g : X ⊗ Y ⟶ V}
    (h : ∀ a b (x : X.obj ⟨a⟩) (y : Y.obj ⟨b⟩),
      f.app ⟨a*b⟩ (pureTensor X Y rfl x y) = g.app ⟨a*b⟩ (pureTensor X Y rfl x y)) : f = g := by
  apply NatTrans.ext
  funext ⟨s⟩
  apply ModuleCat.hom_ext
  ext v
  induction v using convolution_induction X Y s with
  | zero => simp
  | add _ _ hx hy => simp_all
  | pure a b hs x y => subst s; exact h a b x y

/-- An invertible two-cochain scales each convolution summand, with inverse scalar `j(a,b)⁻¹`. -/
def pairScaleIso (j : G → G → kˣ) (X Y : D) : X ⊗ Y ≅ X ⊗ Y where
  hom := pairScale (fun a b => ↑(j a b)) X Y
  inv := pairScale (fun a b => ↑((j a b)⁻¹)) X Y
  hom_inv_id := by apply homogeneousTensor_ext; intros; simp [smul_smul]
  inv_hom_id := by apply homogeneousTensor_ext; intros; simp [smul_smul]

theorem pairScaleIso_natural_left (j : G → G → kˣ) {X Y : D} (f : X ⟶ Y) (Z : D) :
    f ▷ Z ≫ (pairScaleIso j Y Z).hom = (pairScaleIso j X Z).hom ≫ f ▷ Z := by
  apply homogeneousTensor_ext X Z
  intro a b x y
  simp only [pairScaleIso, NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
    pairScale_pureTensor, map_smul]

theorem pairScaleIso_natural_right (j : G → G → kˣ) (Z : D) {X Y : D} (f : X ⟶ Y) :
    Z ◁ f ≫ (pairScaleIso j Z Y).hom = (pairScaleIso j Z X).hom ≫ Z ◁ f := by
  apply homogeneousTensor_ext Z X
  intro a b x y
  simp only [pairScaleIso, NatTrans.comp_app, ModuleCat.comp_apply, whiskerLeft_pureTensor,
    pairScale_pureTensor, map_smul]

omit [Group G] in
private theorem gradeScale_apply (s : G → kˣ) (X : D) (a : G) (x : X.obj ⟨a⟩) :
    (gradeScaleIso s X).hom.app ⟨a⟩ x = (s a : k) • x := rfl

private theorem smulMap_apply {X Y : ModuleCat.{u} k} (r : k) (f : X ⟶ Y) (x : X) :
    (r • f) x = r • f x := rfl

variable {ω η : G → G → G → kˣ} {j : G → G → kˣ} (h : IsAssociatorGauge ω η j)

include h in
theorem gauge_assoc (X Y Z : D) :
    (pairScaleIso j X Y).hom ▷ Z ≫ (pairScaleIso j (X ⊗ Y) Z).hom ≫ (twistAssociator ω X Y Z).hom =
    (twistAssociator η X Y Z).hom ≫ X ◁ (pairScaleIso j Y Z).hom ≫ (pairScaleIso j X (Y ⊗ Z)).hom := by
  apply leftTriple_ext
  intro a b c x y z
  dsimp only
  simp only [pairScaleIso, NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor,
    whiskerLeft_pureTensor, pairScale_pureTensor, twistAssociator_hom_pureTensor, pureTensor_smul_left,
    pureTensor_smul_right, map_smul, smul_smul]
  exact congrArg (fun r : k => r • _) (by simpa only [Units.val_mul, mul_assoc] using congrArg Units.val (h.coherence a b c))

include h in
theorem gauge_left (X : D) :
    (twistLeftUnitor η X).hom =
    (gradeScaleIso (fun _ => (j 1 1)⁻¹) (𝟙_ (D))).hom ▷ X ≫
      (pairScaleIso j (𝟙_ _) X).hom ≫ (twistLeftUnitor ω X).hom := by
  apply homogeneousTensor_ext
  intro a b x y
  by_cases ha : a = 1
  · subst a
    simp only [NatTrans.comp_app, ModuleCat.comp_apply, whiskerRight_pureTensor, gradeScale_apply,
      smulMap_apply, pureTensor_smul_left,
      map_smul, pairScaleIso, pairScale_pureTensor, twistLeftUnitor_hom_app, smul_smul, one_mul]
    exact congrArg (fun r : k => r • _) (by simpa only [Units.val_mul, mul_assoc] using congrArg Units.val (h.left_unit b))
  · have := ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G a ha)
    simp [Subsingleton.elim x 0]

include h in
theorem gauge_right (X : D) :
    (twistRightUnitor η X).hom =
    X ◁ (gradeScaleIso (fun _ => (j 1 1)⁻¹) (𝟙_ (D))).hom ≫
      (pairScaleIso j X (𝟙_ _)).hom ≫ (twistRightUnitor ω X).hom := by
  apply homogeneousTensor_ext
  intro a b x y
  by_cases hb : b = 1
  · subst b
    simp only [NatTrans.comp_app, ModuleCat.comp_apply, whiskerLeft_pureTensor, gradeScale_apply,
      smulMap_apply, pureTensor_smul_right,
      map_smul, pairScaleIso, pairScale_pureTensor, twistRightUnitor_hom_app, smul_smul, mul_one]
    exact congrArg (fun r : k => r • _) (by simpa only [Units.val_mul, mul_assoc] using congrArg Units.val (h.right_unit a))
  · have := ModuleCat.isZero_iff_subsingleton.mp (convolutionUnit_isZero k G b hb)
    simp [Subsingleton.elim y 0]

end GradedVec
namespace TwistedGradedVec
variable {k G : Type u} [Field k] [Group G]
open GradedVec
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
variable {ω η : G → G → G → kˣ} (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)

/-- Changing associator leaves the underlying graded space and each degree-preserving map fixed. -/
def changeTwist : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη := CategoryTheory.Equivalence.refl

instance : (changeTwist hω hη).functor.Linear k := inferInstanceAs ((𝟭 (GradedVec k G)).Linear k)



/-- The unit comparison is scalar multiplication by j(1,1)⁻¹. -/
def gaugeUnit (j : G → G → kˣ) : 𝟙_ (TwistedGradedVec η hη) ≅ (changeTwist hω hη).functor.obj (𝟙_ (TwistedGradedVec ω hω)) :=
  ObjectProperty.isoMk (IsFinite k G) (gradeScaleIso (fun _ => (j 1 1)⁻¹) (𝟙_ (Discrete G ⥤ ModuleCat k)))

/-- The tensorator sends a homogeneous tensor of degrees a,b to j(a,b) times that tensor. -/
def gaugeTensor (j : G → G → kˣ) (X Y : TwistedGradedVec ω hω) :
    (changeTwist hω hη).functor.obj X ⊗ (changeTwist hω hη).functor.obj Y ≅ (changeTwist hω hη).functor.obj (X ⊗ Y) :=
  ObjectProperty.isoMk (IsFinite k G) (pairScaleIso j X.obj Y.obj)

/-- For ω = η · δj the two-cochain intertwines the associators and both unitors. -/
def gaugeCoreMonoidal {j : G → G → kˣ} (h : IsAssociatorGauge ω η j) :
    (changeTwist hω hη).functor.CoreMonoidal where
  εIso := gaugeUnit hω hη j
  μIso := gaugeTensor hω hη j
  μIso_hom_natural_left := by
    intro X Y f Z
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact pairScaleIso_natural_left j f.hom Z.obj
  μIso_hom_natural_right := by
    intro X Y Z f
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact pairScaleIso_natural_right j Z.obj f.hom
  associativity := by
    intro X Y Z
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact gauge_assoc h X.obj Y.obj Z.obj
  left_unitality := by
    intro X
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact gauge_left h X.obj
  right_unitality := by
    intro X
    apply ObjectProperty.hom_ext (IsFinite k G)
    exact gauge_right h X.obj

/-- A two-cochain with coboundary ω/η supplies the strong monoidal structure. -/
@[instance_reducible] def gaugeMonoidal {j : G → G → kˣ} (h : IsAssociatorGauge ω η j) :
    (changeTwist hω hη).functor.Monoidal := (gaugeCoreMonoidal hω hη h).toMonoidal

/-- Cohomologous associators give linearly monoidally equivalent graded categories,
`Vec_G^ω ≃⊗ Vec_G^η`, over any field and for any group. -/
theorem equivalent_of_cohomologous (h : AssociatorCohomologous ω η) :
    ∃ e : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη, Nonempty e.functor.Monoidal ∧ e.functor.Linear k := by
  obtain ⟨j, hj⟩ := h
  exact ⟨changeTwist hω hη, ⟨gaugeMonoidal hω hη hj⟩, inferInstance⟩
end TwistedGradedVec
end CatLib
