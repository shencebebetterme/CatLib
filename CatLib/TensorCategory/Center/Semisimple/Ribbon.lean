/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Balanced
public import CatLib.TensorCategory.Center.PivotalCategory
public import CatLib.TensorCategory.Spherical
public import CatLib.TensorCategory.Pivotal.Spherical.Families
public import CatLib.TensorCategory.Ribbon.Balanced.Spherical

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
/-!
# The ribbon structure of the Drinfeld centre

The pivotal structure that the centre inherits from `C`, followed by the inverse of the Drinfeld
morphism, is a natural balancing. It is compatible with duality, so is a twist, when `C` is
spherical and its trace pairing has no kernel.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalStructure C]

open CatLib.ChosenPivotal (pivotalIso)

namespace Center
open CategoryTheory.Center

/-- The balancing of the centre induced by the pivotal structure: the pivotal isomorphism
followed by the inverse of the Drinfeld morphism. -/
noncomputable abbrev balancing (X : Center C) : X ≅ X :=
  (FusionCenter.pivotalBraidingTwist (inferInstance : PivotalStructure (Center C))).θ.app X

private theorem balancing_comp_drinfeldMorphism (X : Center C) :
    (balancing X).hom ≫ (drinfeldIso X).hom = (pivotalIso X).hom := by
  change ((pivotalIso X).hom ≫ (drinfeldIso X).inv) ≫ (drinfeldIso X).hom = _
  simp

theorem catTrace_eq_balancing {X : Center C} (g : X.1 ⟶ X.1) :
    ChosenPivotal.leftTrace g = η_ X.1 (X.1)ᘁ ≫ (g ≫ (balancing X).hom.f) ▷ (X.1)ᘁ ≫
      (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ := by
  have hd := congrArg (fun t => t.f) (FusionCenter.drinfeldIso_evaluation X)
  change ((drinfeldIso X).hom).f ▷ (X.1)ᘁ ≫ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ =
    (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ at hd
  have hp := congrArg (fun t => t.f) (balancing_comp_drinfeldMorphism X)
  change (balancing X).hom.f ≫ ((drinfeldIso X).hom).f = (pivotalIso X.1).hom at hp
  rw [ChosenPivotal.leftTrace_formula, quantumTraceToDoubleDual, leftQuantumTrace, ← hp]
  refine congrArg (η_ X.1 (X.1)ᘁ ≫ ·) ?_
  erw [← Category.assoc g, comp_whiskerRight, Category.assoc]
  exact congrArg ((g ≫ (balancing X).hom.f) ▷ (X.1)ᘁ ≫ ·) hd

theorem rightCatTrace_eq_balancing {X : Center C} (g : X.1 ⟶ X.1) :
    ChosenPivotal.rightTrace g = η_ X.1 (X.1)ᘁ ≫ ((balancing X).inv.f ≫ g) ▷ (X.1)ᘁ ≫
      (((Xᘁ : Center C).2).β X.1).inv ≫ ε_ X.1 (X.1)ᘁ := by
  have hη := congrArg (fun t => t.f) (coevaluation_rightDual_eq X)
  have hinv : (β_ (Xᘁ : Center C) X).inv.f = (((Xᘁ : Center C).2).β X.1).inv := by
    have h := congrArg (fun t => t.f) (β_ (Xᘁ : Center C) X).hom_inv_id
    change (((Xᘁ : Center C).2).β X.1).hom ≫ (β_ (Xᘁ : Center C) X).inv.f = 𝟙 _ at h
    exact (Iso.hom_comp_eq_id _).1 h
  change η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ = η_ X.1 (X.1)ᘁ ≫ (β_ (Xᘁ : Center C) X).inv.f ≫
    (X.1)ᘁ ◁ ((drinfeldIso X).hom).f at hη
  rw [hinv] at hη
  have hp : ((drinfeldIso X).hom).f ≫ (pivotalIso X.1).inv = (balancing X).inv.f := by
    have h : (drinfeldIso X).hom ≫ (pivotalIso X).inv = (balancing X).inv := by
      rfl
    exact congrArg (fun t => t.f) h
  have hnat : ∀ {U U' : C} (a : U ⟶ U'), (((Xᘁ : Center C).2).β U).inv ≫ (X.1)ᘁ ◁ a =
      a ▷ (X.1)ᘁ ≫ (((Xᘁ : Center C).2).β U').inv := fun {U U'} a => by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact ((Xᘁ : Center C).2).naturality a
  rw [ChosenPivotal.rightTrace_formula, inverseQuantumTrace, hη]
  erw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [← Category.assoc ((drinfeldIso X).hom).f, hp, reassoc_of% (hnat ((balancing X).inv.f ≫ g))]

variable [Preadditive C] [MonoidalPreadditive C] [TraceSpherical C]

/-- Turning the double balancing round the evaluation: the condition for the balancing to be
compatible with duality. -/
theorem balancing_sq_comp_evaluation (h : IsNondegenerateSpherical C) (X : Center C) :
    ((balancing X).hom.f ≫ (balancing X).hom.f) ▷ (X.1)ᘁ ≫
        (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ =
      (((Xᘁ : Center C).2).β X.1).inv ≫ ε_ X.1 (X.1)ᘁ := by
  set δ := (((Xᘁ : Center C).2).β X.1).inv ≫ ε_ X.1 (X.1)ᘁ with hδ
  set d₀ := (balancing X).hom.f ▷ (X.1)ᘁ ≫ (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ with hd₀
  have hp : d₀ = (pivotalIso X.1).hom ▷ (X.1)ᘁ ≫ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ := by
    have hd := congrArg (fun t => t.f) (FusionCenter.drinfeldIso_evaluation X)
    change ((drinfeldIso X).hom).f ▷ (X.1)ᘁ ≫ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ =
      (X.2.β (X.1)ᘁ).hom ≫ ε_ X.1 (X.1)ᘁ at hd
    have hb := congrArg (fun t => t.f) (balancing_comp_drinfeldMorphism X)
    change (balancing X).hom.f ≫ ((drinfeldIso X).hom).f = (pivotalIso X.1).hom at hb
    rw [hd₀, ← hd, ← hb]
    exact (comp_whiskerRight_assoc _ _ _ _).symm
  obtain ⟨a, ha⟩ : ∃ a : X.1 ⟶ X.1, a ▷ (X.1)ᘁ ≫ d₀ = δ := by
    refine ⟨((ρ_ X.1).inv ≫ X.1 ◁ η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ≫ (α_ _ _ _).inv ≫ δ ▷ ((X.1)ᘁ)ᘁ ≫
      (λ_ _).hom) ≫ (pivotalIso X.1).inv, ?_⟩
    rw [hp, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    calc
      _ = 𝟙 _ ⊗≫ X.1 ◁ η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ▷ (X.1)ᘁ ⊗≫
          (δ ▷ (((X.1)ᘁ)ᘁ ⊗ (X.1)ᘁ) ≫ 𝟙_ C ◁ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X.1 ◁ (η_ (X.1)ᘁ ((X.1)ᘁ)ᘁ ▷ (X.1)ᘁ ⊗≫ (X.1)ᘁ ◁ ε_ (X.1)ᘁ ((X.1)ᘁ)ᘁ) ⊗≫
          δ ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  have htr : ∀ g : X.1 ⟶ X.1,
      ChosenPivotal.leftTrace g = ChosenPivotal.leftTrace (g ≫ a ≫ (balancing X).inv.f) := fun g => by
    have h1 : ChosenPivotal.rightTrace g = ChosenPivotal.leftTrace (((balancing X).inv.f ≫ g) ≫ a) := by
      rw [rightCatTrace_eq_balancing, catTrace_eq_balancing, ← hδ, ← ha, hd₀]
      simp
    rw [ChosenPivotal.trace_eq, h1, Category.assoc, ChosenPivotal.leftTrace_comp_comm, Category.assoc]
  have hzero : a ≫ (balancing X).inv.f - 𝟙 X.1 = 0 := h _ fun g => by
    rw [Preadditive.comp_sub, ChosenPivotal.leftTrace_sub, Category.comp_id, ← htr g, sub_self]
  have ha' : a = (balancing X).hom.f := by
    have h2 := congrArg (fun t => t ≫ (balancing X).hom.f) (sub_eq_zero.1 hzero)
    have hi : (balancing X).inv.f ≫ (balancing X).hom.f = 𝟙 X.1 :=
      congrArg (fun t => t.f) (balancing X).inv_hom_id
    simpa only [Category.assoc, hi, Category.comp_id, Category.id_comp] using h2
  rw [← ha, ha', hd₀, comp_whiskerRight, Category.assoc]

/-- The balancing of the dual is the transpose of the balancing. -/
theorem balancing_rightDual (h : IsNondegenerateSpherical C) (X : Center C) :
    (balancing (Xᘁ : Center C)).hom = (balancing X).homᘁ := by
  have key : ((balancing X).hom ≫ (balancing X).hom) ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ =
      (β_ (Xᘁ : Center C) X).inv ≫ ε_ X Xᘁ := by
    apply Center.Hom.ext
    have hinv : (β_ (Xᘁ : Center C) X).inv.f = (((Xᘁ : Center C).2).β X.1).inv := by
      have h := congrArg (fun t => t.f) (β_ (Xᘁ : Center C) X).hom_inv_id
      change (((Xᘁ : Center C).2).β X.1).hom ≫ (β_ (Xᘁ : Center C) X).inv.f = 𝟙 _ at h
      exact (Iso.hom_comp_eq_id _).1 h
    change _ = (β_ (Xᘁ : Center C) X).inv.f ≫ ε_ X.1 (X.1)ᘁ
    rw [hinv]
    exact balancing_sq_comp_evaluation h X
  rw [Iso.eq_inv_comp] at key
  let t := FusionCenter.pivotalBraidingTwist (inferInstance : PivotalStructure (Center C))
  have n : (ε_ X Xᘁ) ≫ t.θ.hom.app (𝟙_ (Center C)) =
      t.θ.hom.app (Xᘁ ⊗ X) ≫ ε_ X Xᘁ := t.θ.hom.naturality (ε_ X Xᘁ)
  rw [t.tensor.app_tensor, FusionCenter.twist_tensorUnit t] at n
  simp only [Functor.id_obj, Category.comp_id, tensorHom_def, Category.assoc] at n
  conv_lhs at n => rw [← key, BraidedCategory.braiding_naturality_left_assoc]
  rw [cancel_epi, cancel_epi, ← whisker_exchange_assoc] at n
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc] at n
  apply whiskerRight_comp_evaluation_injective (X := X)
  rw [rightAdjointMate_comp_evaluation]
  exact (cancel_epi (Xᘁ ◁ (balancing X).hom)).mp n.symm

/-- The ribbon structure of the Drinfeld centre of a spherical category with non-degenerate trace
pairing: the twist is the inherited pivotal isomorphism followed by the inverse of the Drinfeld
morphism, so that the pivotal structure of the ribbon structure is the one inherited from `C`.
Non-degeneracy of the trace pairing is the form in which semisimplicity is used. -/
@[instance_reducible]
noncomputable def ribbonCategory (h : IsNondegenerateSpherical C) :
    RibbonStructure (Center C) where
  toBraidingTwist := FusionCenter.pivotalBraidingTwist inferInstance
  ribbon X := (balancing_rightDual h X).symm

end Center

end CatLib.FusionCategory
