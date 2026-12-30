/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:11:39 +08:00
-/
module

public import CatLib.FusionCategory.Grading.HalfBraidingConjugation
public import CatLib.FusionCategory.Grading.HomogeneousCancellation
public import CatLib.FusionCategory.Center.RelativeFusion
public import CatLib.FusionCategory.Grading.RelativeSemisimple
public import CatLib.FusionCategory.Dimension.IntrinsicNonzero
public import CatLib.TensorCategory.Crossed.Support
public import CatLib.FusionCategory.Grading.TensorSupport

/-!
# Translating morphisms between restricted central objects

Given a relative central morphism between two ordinary central objects,
move it through an object of degree `g`. The resulting morphism is the
tensor of a unique coefficient with the identity of the test object.
The coefficient belongs to the relative center and composes in the order
of multiplication in `G`. See Gelaki–Naidu–Nikshych, §3.1, (22)–(24).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι P)
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι P)
open CentralTransport

/-- The neutral component is a tensor subcategory. -/
theorem neutral_isTensor : IsTensorSubcategory (P) :=
  γ.neutralClasses.isTensor

/-- The only dimension condition needed for semisimplicity of the
relative center is on its test subcategory. -/
def NeutralNonzero : Prop :=
  letI := γ.neutral_isTensor.rigidCategory
  TensorCategory.globalDim k (γ.Component 1) ≠ 0

instance [CharZero k] : Fact γ.NeutralNonzero := by
  let := γ.neutralFusionCategory
  exact ⟨FusionCategory.intrinsicDim_ne_zero k (γ.Component 1)⟩

/-- The fusion structure on the actual category of relative half-braidings. -/
@[instance_reducible] def relativeFusion [n : Fact γ.NeutralNonzero] : FusionCategory k R := by
  let := γ.neutral_isTensor.rigidCategory
  let := RelativeCenter.finiteTensorOfAdjunction k (P).ι
    (RelativeEnd.finiteAdjunction k γ.neutral_isTensor).2
  let : IsFusionCategory k R := {
    semisimple := γ.neutral_isTensor.relativeCenter_semisimple
      (IsMultifusionCategory.semisimple k) k (Set.toFinite _) n.out }
  exact FusionCategory.ofExisting k R

/-- Ordinary half-braidings generate the relative center under retracts.
Only the target of restriction has to be semisimple. -/
theorem relativeRetracts [Fact γ.NeutralNonzero] (X : R) :
    ∃ Z : Center C, Nonempty (Retract X ((J).obj Z)) := by
  let := γ.relativeFusion
  exact IsDominant.exists_retract k (RelativeEnd.dominant_restrict k γ.neutral_isTensor) X

variable (hf : γ.IsFaithful) {Z W U V : Center C}

theorem relative_comm (f : (J).obj Z ⟶ (J).obj W) {X : C} (h : (P) X) :
    conjugate Z W f.f X = f.f ▷ X :=
  (conjugate_eq_iff ..).mpr (f.comm ⟨X,h⟩)

include hf in
theorem exists_translatedCoefficient (g : G) (f : (J).obj Z ⟶ (J).obj W) :
    ∃ a : (J).obj Z ⟶ (J).obj W, ∀ X, γ.component k C g X → conjugate Z W f.f X = a.f ▷ X := by
  obtain ⟨a,eq,_⟩ := γ.existsUnique_component_map hf g (conjugate Z W f.f)
    (conjugate_natural f.f) (fun X Y _ h => conjugate_tensor f.f f.f X Y (γ.relative_comm f h))
  refine ⟨⟨a,fun Y => (conjugate_eq_iff (Z := Z) (W := W) a a Y.obj).mp ?_⟩,eq⟩
  apply γ.cancel_component hf g
  intro X hx
  have h := (conjugate_tensor f.f a Y.obj X (eq X hx)).symm.trans
    (eq _ (by simpa using γ.tensor_support Y.property hx))
  apply (cancel_mono (α_ W.1 Y.obj X).hom).mp
  apply (cancel_epi (α_ Z.1 Y.obj X).inv).mp
  rw [h, associator_naturality_left, Iso.inv_hom_id_assoc]

/-- The unique coefficient of the transported map. -/
def translatedCoefficient (g : G) (f : (J).obj Z ⟶ (J).obj W) : (J).obj Z ⟶ (J).obj W :=
  (γ.exists_translatedCoefficient hf g f).choose

/-- The crossing square, evaluated on every object of degree `g`. -/
@[reassoc] theorem translatedCoefficient_comm {g : G} (f : (J).obj Z ⟶ (J).obj W)
    {X : C} (h : γ.component k C g X) :
    (γ.translatedCoefficient hf g f).f ▷ X ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ X ◁ f.f :=
  (conjugate_eq_iff ..).mp ((γ.exists_translatedCoefficient hf g f).choose_spec X h)

theorem translatedCoefficient_eq {g : G} (f a : (J).obj Z ⟶ (J).obj W)
    (h : ∀ X, γ.component k C g X →
      a.f ▷ X ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ X ◁ f.f) : γ.translatedCoefficient hf g f = a := by
  apply RelativeCenter.Hom.ext
  apply γ.cancel_component hf g
  intro X hx
  exact (cancel_mono (W.2.β X).hom).mp ((γ.translatedCoefficient_comm hf f hx).trans (h X hx).symm)

@[simp] theorem translatedCoefficient_one (f : (J).obj Z ⟶ (J).obj W) :
    γ.translatedCoefficient hf 1 f = f :=
  γ.translatedCoefficient_eq hf f f (fun X hx => f.comm ⟨X,hx⟩)

@[simp] theorem translatedCoefficient_map (g : G) (f : Z ⟶ W) :
    γ.translatedCoefficient hf g ((J).map f) = (J).map f :=
  γ.translatedCoefficient_eq hf _ _ (fun X _ => f.comm X)

@[simp] theorem translatedCoefficient_id (g : G) (Z : Center C) :
    γ.translatedCoefficient hf g (𝟙 ((J).obj Z)) = 𝟙 _ :=
  γ.translatedCoefficient_map hf g (𝟙 Z)

@[simp] theorem translatedCoefficient_comp (g : G) (f : (J).obj Z ⟶ (J).obj W)
    (p : (J).obj W ⟶ (J).obj U) :
    γ.translatedCoefficient hf g (f ≫ p) = γ.translatedCoefficient hf g f ≫ γ.translatedCoefficient hf g p := by
  apply γ.translatedCoefficient_eq
  intro X hx
  change ((γ.translatedCoefficient hf g f).f ≫ (γ.translatedCoefficient hf g p).f) ▷ X ≫ _ = _ ≫ X ◁ (f.f ≫ p.f)
  rw [comp_whiskerRight, Category.assoc, translatedCoefficient_comm _ _ p hx, translatedCoefficient_comm_assoc _ _ f hx,
    whiskerLeft_comp]

@[simp] theorem translatedCoefficient_mul (g h : G) (f : (J).obj Z ⟶ (J).obj W) :
    γ.translatedCoefficient hf g (γ.translatedCoefficient hf h f) = γ.translatedCoefficient hf (g * h) f := by
  apply RelativeCenter.Hom.ext
  apply γ.cancel_component hf g
  intro X hx
  apply γ.cancel_component hf h
  intro Y hy
  apply (cancel_mono (α_ W.1 X Y).hom).mp
  apply (cancel_epi (α_ Z.1 X Y).inv).mp
  have H := conjugate_tensor f.f (γ.translatedCoefficient hf h f).f X Y
    ((γ.exists_translatedCoefficient hf h f).choose_spec Y hy)
  erw [associator_naturality_left (γ.translatedCoefficient hf (g*h) f).f, Iso.inv_hom_id_assoc,
    ← (γ.exists_translatedCoefficient hf g (γ.translatedCoefficient hf h f)).choose_spec X hx,
    ← H, (γ.exists_translatedCoefficient hf (g*h) f).choose_spec _ (γ.tensor_support hx hy)]
  rfl

@[simp] theorem translatedCoefficient_smul (g : G) (f : (J).obj Z ⟶ (J).obj W) (r : k) :
    γ.translatedCoefficient hf g (r • f) = r • γ.translatedCoefficient hf g f := by
  apply γ.translatedCoefficient_eq
  intro X hx
  change (r • (γ.translatedCoefficient hf g f).f) ▷ X ≫ _ = _ ≫ X ◁ (r • f.f)
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, γ.translatedCoefficient_comm hf f hx]

/-- Restriction preserves tensor products definitionally, so the coefficients
of a tensor product are computed without comparisons. -/
theorem translatedCoefficient_tensor (g : G) (f : (J).obj Z ⟶ (J).obj W) (p : (J).obj U ⟶ (J).obj V) :
    γ.translatedCoefficient hf g (Z := Z ⊗ U) (W := W ⊗ V) (f ⊗ₘ p) =
      γ.translatedCoefficient hf g f ⊗ₘ γ.translatedCoefficient hf g p := by
  apply γ.translatedCoefficient_eq
  intro X hx
  have e := tensor_comm f.f _ p.f _ X (γ.translatedCoefficient_comm hf f hx) (γ.translatedCoefficient_comm hf p hx)
  simp only [MonoidalCategory.tensorHom_def] at e ⊢
  exact e

end CatLib.FusionGrading
