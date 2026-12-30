/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:32:19 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeEnhanced

/-!
# Projectors for the graded center

A homogeneous object `V` of nonzero pivotal dimension presents the inverse
translate of `A` as a direct summand of `V* ⊗ A ⊗ V`. The transition
between two presentations can be evaluated using only the neutral
half-braiding, the pivot and the dimension of the source.

Adapted from quantum-topology 4934c65, R1449, GCentre/Construction,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical
attribute [local instance] relativeFusion relativeFintype
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace RelativeTranslation
section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [TensorCategory k C]
    (p : PivotalStructure C) {V X Y Z : C}

/-- Close on the left using the chosen pairing, normalized by the pivotal dimension. -/
def project (V : C) (f : X ⟶ V ⊗ Y) : (Vᘁ : C) ⊗ X ⟶ Y :=
  (p.scalarDim k V)⁻¹ • (tensorLeftHomEquiv X V (Vᘁ : C) Y).symm f

theorem project_post (f : X ⟶ V ⊗ Y) (a : Y ⟶ Z) :
    project k p V (f ≫ V ◁ a) = project k p V f ≫ a := by
  unfold project
  rw [Linear.smul_comp]
  congr 1
  apply (tensorLeftHomEquiv X V (Vᘁ : C) Z).injective
  rw [Equiv.apply_symm_apply, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]

theorem project_pre (a : X ⟶ Y) (f : Y ⟶ V ⊗ Z) :
    project k p V (a ≫ f) = (Vᘁ : C) ◁ a ≫ project k p V f := by
  rw [project, project, tensorLeftHomEquiv_symm_naturality, Linear.comp_smul]

theorem project_right {W : C} (f : X ⊗ V ⟶ V ⊗ Y) :
    ((α_ (Vᘁ : C) (X ⊗ V) W).hom ≫ (Vᘁ : C) ◁ (α_ X V W).hom) ≫
      project k p V ((α_ _ _ _).inv ≫ f ▷ W ≫ (α_ _ _ _).hom) = project k p V f ▷ W := by
  unfold project
  rw [Linear.comp_smul, MonoidalLinear.smul_whiskerRight]
  congr 1
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

end
end RelativeTranslation

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "T" g:max => act R g

namespace RelativeTranslation
variable (s : RelativeTranslation γ hf) (p : PivotalStructure C) {g : G} {V W X : C}

/-- Include the translate using the cup of the chosen homogeneous object. -/
def inclusion (hv : γ.component k C g V) (A : R) :
    ((T g⁻¹).obj A).1 ⟶ (Vᘁ : C) ⊗ (A.1 ⊗ V) :=
  (ρ_ _).inv ≫ _ ◁ rotationCup p V ≫ (α_ _ _ _).inv ≫
    (s.test (γ.rightDual_support hv) A).hom ▷ V ≫ (α_ _ _ _).hom

/-- Project back by the enhanced exchange, normalizing by the dimension. -/
def projection (hv : γ.component k C g V) (A : R) :
    (Vᘁ : C) ⊗ (A.1 ⊗ V) ⟶ ((T g⁻¹).obj A).1 :=
  project k p V (s.enhanced hv A).hom

/-- The pivotal cup and the neutral half-braiding, before projecting. -/
def openExchange (hv : γ.component k C g V) (hx : γ.component k C g X) (A : R) :
    A.1 ⊗ X ⟶ X ⊗ ((Vᘁ : C) ⊗ (A.1 ⊗ V)) :=
  A.1 ◁ ((ρ_ X).inv ≫ X ◁ rotationCup p V ≫ (α_ X (Vᘁ : C) V).inv) ≫
    (α_ A.1 (X ⊗ (Vᘁ : C)) V).inv ≫
    (A.2.β ⟨X ⊗ (Vᘁ : C), by simpa using γ.tensor_support hx (γ.rightDual_support hv)⟩).hom ▷ V ≫
    (α_ _ _ _).hom ≫ (α_ _ _ _).hom

/-- Compute the unprojected exchange by factoring across the inverse translate. -/
theorem openExchange_eq (hv : γ.component k C g V) (hx : γ.component k C g X) (A : R) :
    openExchange p hv hx A = (s.enhanced hx A).hom ≫ X ◁ s.inclusion p hv A := by
  unfold openExchange inclusion
  rw [s.enhanced_test hx (γ.rightDual_support hv)]
  calc
    _ = 𝟙 (A.1 ⊗ X) ⊗≫
        ((A.1 ⊗ X) ◁ rotationCup p V ≫ (s.enhanced hx A).hom ▷ ((Vᘁ : C) ⊗ V)) ⊗≫
        X ◁ ((s.test (γ.rightDual_support hv) A).hom ▷ V) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem inclusion_projection (hp : p.IsSpherical) (hv : γ.component k C g V)
    (hd : p.scalarDim k V ≠ 0) (A : R) :
    s.inclusion p hv A ≫ s.projection p hv A = 𝟙 _ := by
  let B := (T g⁻¹).obj A
  have hu := neutral_cup (γ := γ)
    (show γ.component k C 1 ((Vᘁ : C) ⊗ V) by
      simpa using γ.tensor_support (γ.rightDual_support hv) hv) B (rotationCup p V)
  rw [s.test_enhanced hv (γ.rightDual_support hv)] at hu
  have e : rotationCup p V ≫ ε_ V (Vᘁ : C) = p.scalarDim k V • 𝟙 (𝟙_ C) := by
    have h := p.rightTrace_id V
    rw [PivotalStructure.rightTrace, whiskerLeft_id, Category.id_comp, ← hp, p.asHom_dim k] at h
    exact h
  unfold inclusion projection project
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  rw [Linear.comp_smul]
  simp only [Category.assoc]
  rw [reassoc_of% hu]
  change (p.scalarDim k V)⁻¹ • ((λ_ B.1).inv ≫ rotationCup p V ▷ B.1 ≫
    ε_ V (Vᘁ : C) ▷ B.1 ≫ (λ_ B.1).hom) = 𝟙 _
  rw [← comp_whiskerRight_assoc, e, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id,
    inv_smul_smul₀ hd]

/-- The transition depends only on the original relative half-braiding. -/
def transition (hv : γ.component k C g V) (hw : γ.component k C g W) (A : R) :
    (Vᘁ : C) ⊗ (A.1 ⊗ V) ⟶ (Wᘁ : C) ⊗ (A.1 ⊗ W) :=
  project k p V (openExchange p hw hv A)

theorem transition_eq (hv : γ.component k C g V) (hw : γ.component k C g W) (A : R) :
    transition p hv hw A = s.projection p hv A ≫ s.inclusion p hw A := by
  unfold transition projection
  rw [s.openExchange_eq p hw hv, project_post]

/-- Cutting the unprojected exchange down to this image recovers the action. -/
theorem openExchange_projection (hp : p.IsSpherical) (hv : γ.component k C g V)
    (hd : p.scalarDim k V ≠ 0) (hx : γ.component k C g X) (A : R) :
    openExchange p hv hx A ≫ X ◁ s.projection p hv A = (s.enhanced hx A).hom := by
  rw [s.openExchange_eq, Category.assoc, ← whiskerLeft_comp,
    s.inclusion_projection p hp hv hd, whiskerLeft_id, Category.comp_id]

include s in
/-- Change the homogeneous object used in the presentation. -/
theorem transition_comp (hp : p.IsSpherical) (hv : γ.component k C g V)
    (hw : γ.component k C g W) (hd : p.scalarDim k W ≠ 0) (hx : γ.component k C g X)
    (A : R) :
    transition p hv hw A ≫ transition p hw hx A = transition p hv hx A := by
  rw [s.transition_eq p, s.transition_eq p, s.transition_eq p, Category.assoc,
    ← Category.assoc (s.inclusion _ _ _), s.inclusion_projection p hp hw hd, Category.id_comp]

include s in
/-- The transition at a single homogeneous object is an idempotent. -/
theorem transition_idempotent (hp : p.IsSpherical) (hv : γ.component k C g V)
    (hd : p.scalarDim k V ≠ 0) (A : R) :
    transition p hv hv A ≫ transition p hv hv A = transition p hv hv A :=
  s.transition_comp p hp hv hv hd hv A

/-- The canonical comparison on the images of two projectors is the identity. -/
theorem connecting (hp : p.IsSpherical) (hv : γ.component k C g V)
    (dv : p.scalarDim k V ≠ 0) (hw : γ.component k C g W) (dw : p.scalarDim k W ≠ 0)
    (A : R) :
    s.inclusion p hv A ≫ transition p hv hw A ≫ s.projection p hw A = 𝟙 _ := by
  rw [s.transition_eq p, Category.assoc, s.inclusion_projection p hp hw dw, Category.comp_id,
    s.inclusion_projection p hp hv dv]

/-- The projection intertwines a morphism with its translate. -/
@[reassoc] theorem projection_natural (hv : γ.component k C g V) {A B : R} (f : A ⟶ B) :
    (Vᘁ : C) ◁ (f.f ▷ V) ≫ s.projection p hv B =
      s.projection p hv A ≫ ((T g⁻¹).map f).f := by
  unfold projection
  rw [← project_pre, s.enhanced_natural, project_post]

/-- Compute the translation on arrows directly from the splitting. -/
theorem map_eq (hp : p.IsSpherical) (hv : γ.component k C g V) (dv : p.scalarDim k V ≠ 0)
    {A B : R} (f : A ⟶ B) :
    ((T g⁻¹).map f).f = s.inclusion p hv A ≫ (Vᘁ : C) ◁ (f.f ▷ V) ≫ s.projection p hv B := by
  rw [s.projection_natural, ← Category.assoc, s.inclusion_projection p hp hv dv, Category.id_comp]

/-- On homogeneous relative central objects, the exchange with the
inverse translate cancels the crossed braiding. -/
theorem enhanced_cross (B : R) (hB : γ.relativeGrading.component k R g B) (A : R) :
    letI := s.tensorAction
    (s.enhanced ((γ.relativeGrading_component g B).mp hB) A).hom ≫
      (s.crossing.cross hB ((T g⁻¹).obj A)).hom.f ≫
        ((cancelIsoOfMul R (mul_inv_cancel g)).hom.app A).f ▷ B.1 = 𝟙 _ := by
  let := s.tensorAction
  let e := (cancelIsoOfMul R (mul_inv_cancel g)).app A
  let a := s.test ((γ.relativeGrading_component g B).mp hB) ((T g⁻¹).obj A)
  change (e.inv.f ▷ B.1 ≫ a.hom) ≫ a.inv ≫ e.hom.f ▷ B.1 = _
  have h := congrArg RelativeCenter.Hom.f e.inv_hom_id
  change e.inv.f ≫ e.hom.f = 𝟙 _ at h
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h, id_whiskerRight]
  rfl

omit [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
/-- Each degree has a simple representative with invertible dimension. -/
theorem exists_anchor (h : γ.IsFaithful) (g : G) :
    ∃ V, γ.component k C g V ∧ p.scalarDim k V ≠ 0 := by
  obtain ⟨i, rfl⟩ := h g
  exact ⟨i.rep, (γ.component_simple_rep _ i).mpr rfl,
    FusionCenter.simple_quantumDimension_ne_zero k (X := i.rep) (p.iso.app i.rep)⟩

/-- The inclusions form a cone over the transition maps. -/
theorem inclusion_transition (hp : p.IsSpherical) (hv : γ.component k C g V)
    (dv : p.scalarDim k V ≠ 0) (hw : γ.component k C g W) (A : R) :
    s.inclusion p hv A ≫ transition p hv hw A = s.inclusion p hw A := by
  rw [s.transition_eq p, ← Category.assoc, s.inclusion_projection p hp hv dv, Category.id_comp]

/-- Universal property of the inverse translate on underlying objects.
A compatible family of maps to the uncut presentations factors uniquely
through the inverse translate. -/
theorem transition_limit (hp : p.IsSpherical) (g : G) (A : R) (D : C)
    (c : ∀ V : C, γ.component k C g V → p.scalarDim k V ≠ 0 →
      (D ⟶ (Vᘁ : C) ⊗ (A.1 ⊗ V)))
    (hc : ∀ V W hv dv hw dw, c V hv dv ≫ transition p hv hw A = c W hw dw) :
    ∃! u : D ⟶ ((T g⁻¹).obj A).1, ∀ V hv dv, u ≫ s.inclusion p hv A = c V hv dv := by
  obtain ⟨V,hv,dv⟩ := exists_anchor p hf g
  refine ⟨c V hv dv ≫ s.projection p hv A, ?_, ?_⟩
  · intro W hw dw
    rw [Category.assoc, ← s.transition_eq p]
    exact hc V W hv dv hw dw
  · intro u hu
    rw [← hu V hv dv, Category.assoc, s.inclusion_projection p hp hv dv, Category.comp_id]

end RelativeTranslation
end CatLib.FusionGrading
