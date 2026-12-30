/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected proofs adapted for CatLib from quantum-topology cc485809,
GCentre/Ribbon and GCrossed/TwistDual.
-/
module

public import CatLib.FusionCategory.Grading.RelativeTransportTwist
public import CatLib.TensorCategory.PivotalTrace.Properties

/-! # Crossed ribbon duality of a graded center in arbitrary rank -/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory Anchor FusionCenter
attribute [local instance] neutralMonoidal relativeRigid relativeIsTensor ChosenPivotal.leftDualPairing
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {k : Type*} [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] {γ : SemisimpleGrading k C G}
local notation "ss" => SemisimpleMultitensorCategory.semisimple (k := k) (C := C)
local notation "R" => RelativeCenter (ObjectProperty.ι (component k γ 1))

namespace Crossing

variable (a : ∀ g, Anchor k γ g)


theorem invComp_naturality (g : G) {X Y : R} (f : X ⟶ Y) :
    (family a g⁻¹).map ((family a g).map f) ≫ invComp a g Y = invComp a g X ≫ f := by
  have h1 := (compIso a g⁻¹ g).hom.naturality f
  have h2 := (eqToIso (congrArg (family a) (inv_mul_cancel g))).hom.naturality f
  have h3 := (oneIso a).hom.naturality f
  simp only [eqToIso.hom, eqToHom_app] at h2
  simp only [Functor.comp_map] at h1
  simp only [Functor.id_map] at h3
  change _ ≫ ((compIso a g⁻¹ g).hom.app Y ≫
      eqToHom (congrArg (fun m => (family a m).obj Y) (inv_mul_cancel g)) ≫
      (oneIso a).hom.app Y) =
    ((compIso a g⁻¹ g).hom.app X ≫
      eqToHom (congrArg (fun m => (family a m).obj X) (inv_mul_cancel g)) ≫
      (oneIso a).hom.app X) ≫ f
  simp only [Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, h3]

variable [p : PivotalStructure (RelativeCenter (component k γ 1).ι)]

theorem twist_naturality (g : G) {X Y : R} (hX : component k γ g X.1)
    (hY : component k γ g Y.1) (f : X ⟶ Y) :
    f ≫ twist a g Y hY = twist a g X hX ≫ (family a g).map f := by
  unfold twist
  rw [← Pivotal.rightPartialTrace_comp_left, naturality_left a hX hY f Y,
    ← Pivotal.rightPartialTrace_cyclic _ _ _ _ f (ChosenPivotal.matesAgree f),
    naturality_right a hX f, Pivotal.rightPartialTrace_comp_right]

theorem dualTwist_naturality (g : G) {X Z : R}
    (hX : component k γ g⁻¹ ((family a g).obj (Xᘁ : R)).1)
    (hZ : component k γ g⁻¹ ((family a g).obj (Zᘁ : R)).1) (f : Z ⟶ X) :
    (family a g).map (fᘁ) ≫ dualTwist a g Z hZ = dualTwist a g X hX ≫ fᘁ := by
  simp only [dualTwist, Category.assoc]
  rw [reassoc_of% twist_naturality a g⁻¹ hX hZ ((family a g).map (fᘁ)),
    invComp_naturality]

/-- The inverse braiding followed by an evaluation is natural. -/
theorem braiding_inv_evaluation_naturality (g : G) {X Z : R} (hX : component k γ g X.1)
    (hZ : component k γ g Z.1) (f : Z ⟶ X) :
    (family a g).obj (Xᘁ : R) ◁ f ≫ (cross a (X := X) hX (Xᘁ : R)).inv ≫ ε_ (Xᘁ : R) X =
      (family a g).map (fᘁ) ▷ Z ≫ (cross a (X := Z) hZ (Zᘁ : R)).inv ≫ ε_ (Zᘁ : R) Z := by
  have h1 : (family a g).obj (Xᘁ : R) ◁ f ≫ (cross a (X := X) hX (Xᘁ : R)).inv =
      (cross a (X := Z) hZ (Xᘁ : R)).inv ≫ f ▷ (Xᘁ : R) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      naturality_left a hZ hX f]
  have h2 : f ▷ (Xᘁ : R) ≫ ε_ (Xᘁ : R) X = Z ◁ (fᘁ) ≫ ε_ (Zᘁ : R) Z := by
    have hf : (fᘁ : (Xᘁ : R) ⟶ (Zᘁ : R)) = Pivotal.rightMate Z (Zᘁ : R) X (Xᘁ : R) f := rfl
    rw [hf, ChosenPivotal.matesAgree f]
    exact (Pivotal.leftMate_evaluation Z (Zᘁ : R) X (Xᘁ : R) f).symm
  have h3 : (family a g).map (fᘁ) ▷ Z ≫ (cross a (X := Z) hZ (Zᘁ : R)).inv =
      (cross a (X := Z) hZ (Xᘁ : R)).inv ≫ Z ◁ (fᘁ) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      naturality_right a hZ (fᘁ)]
  rw [reassoc_of% h1, h2, reassoc_of% h3]


omit p in
theorem dual_degree (g : G) (X : R) (hX : component k γ g X.1) :
    component k γ g⁻¹ ((family a g).obj (Xᘁ : R)).1 := by
  have d : component k γ g⁻¹ (Xᘁ : R).1 := component_rightDual k γ hX
  simpa using degree (a g) d

variable (fin : ∀ g : G, Set.Finite {i : SimpleClass C | γ.degree i = g})
    (nz : letI := (neutralTensor k γ).rigidCategory
          TensorCategory.globalDim k (component k γ 1).FullSubcategory ≠ 0)
include fin nz

theorem simple_twist_dual (hp : p.IsSpherical) (g : G) (X : R) [Simple X]
    (hX : component k γ g X.1) (hY : component k γ g⁻¹ ((family a g).obj (Xᘁ : R)).1) :
    dualTwist a g X hY ▷ X ≫ ε_ X (Xᘁ : R) =
      (cross a (X := X) hX (Xᘁ : R)).inv ≫ ε_ (Xᘁ : R) X := by
  let := relativeTensor k γ
  let := relativeSemisimple k γ fin nz
  let := simple_rightDual_of_simple k X
  let := action a
  let := tensorAction a
  have : (family a g).IsEquivalence :=
    (CategoricalGroupAction.equivalence R g).isEquivalence_functor
  let := simple_obj (family a g) (Xᘁ : R)
  have hend : ∀ f : (Xᘁ : R) ⟶ (Xᘁ : R), ∃ c : k, f = c • 𝟙 _ := by
    intro f
    obtain ⟨c,e⟩ := exists_smul_id_eq
      (TensorCategory.bijective_algebraMap_end_of_simple k (Xᘁ : R)) f
    exact ⟨c,e.symm⟩
  have hschur : ∀ f : (family a g).obj (Xᘁ : R) ⟶ (Xᘁ : R), f ≠ 0 → IsIso f :=
    fun _ h => isIso_of_hom_simple h
  have hdim : ChosenPivotal.leftTrace (𝟙 (Xᘁ : R)) ≠ 0 := by
    change (p.leftTrace (𝟙 (Xᘁ : R))) ≠ 0
    rw [PivotalStructure.leftTrace_id]
    exact fun h => leftQuantumTrace_ne_zero_of_semisimple k (relativeCenter_semisimple k γ fin nz)
      (X := (Xᘁ : R)) (p.iso.app _) (End.ext h)
  have key := ChosenPivotal.kink_whiskerRight_evaluation hp
    (cross a (X := X) hX (Xᘁ : R)) _
    (dualTwist_hexagon a g X hX hY _) hend hschur hdim
  rw [Pivotal.rightPartialTrace_comp_right] at key
  exact key

/-- Self-duality of the crossed twist in every degree. The check on simple
summands uses only the finite support of the object being tested. -/
theorem twist_dual (hp : p.IsSpherical) (g : G) (X : R)
    (hX : component k γ g X.1) (hY : component k γ g⁻¹ ((family a g).obj (Xᘁ : R)).1) :
    dualTwist a g X hY ▷ X ≫ ε_ X (Xᘁ : R) =
      (family a g).obj (Xᘁ : R) ◁ twist a g X hX ≫
        (μIso a g (Xᘁ : R) X).hom ≫ (family a g).map (ε_ X (Xᘁ : R)) ≫ (εIso a g).inv := by
  rw [dual_crossing_evaluation]
  let := relativeTensor k γ
  let := action a
  have : (family a g).IsEquivalence :=
    (CategoricalGroupAction.equivalence R g).isEquivalence_functor
  apply Semisimple.map_ext_simple (tensorLeft ((family a g).obj (Xᘁ : R)))
    (relativeCenter_semisimple k γ fin nz X)
  intro i f
  by_cases hz : f = 0
  · simp [hz]
  let := mono_of_nonzero_from_simple hz
  let U := RelativeCenter.forget (component k γ 1).ι
  have hi : component k γ g i.rep.1 := (simpleSupport _).prop_of_mono (U.map f) hX
  have hd := dual_degree a g i.rep hi
  change (family a g).obj (Xᘁ : R) ◁ f ≫ _ = (family a g).obj (Xᘁ : R) ◁ f ≫ _
  rw [braiding_inv_evaluation_naturality a g hX hi f,
    ← simple_twist_dual a fin nz hp g i.rep hi hd, ← comp_whiskerRight_assoc,
    dualTwist_naturality a g hY hd f, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

end Crossing
end CatLib.SemisimpleGrading
