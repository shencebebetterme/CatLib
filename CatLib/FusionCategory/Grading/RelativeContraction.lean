/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:36:14 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeProjector

/-!
# Tensor comparisons from the projectors of the graded center

The tensorator is induced by contraction of the adjacent middle pair
in the presentations of two inverse translates.

The construction addresses quantum-topology 4934c65, R1449,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading.RelativeTranslation
open CategoryTheory MonoidalCategory CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {L V A B X Y : C}

/-- First move the right factor across the test object, then the left. -/
def paired (f : X ⊗ L ⟶ L ⊗ A) (g : Y ⊗ L ⟶ L ⊗ B) : (X ⊗ Y) ⊗ L ⟶ L ⊗ (A ⊗ B) :=
  (α_ _ _ _).hom ≫ X ◁ g ≫ (α_ _ _ _).inv ≫ f ▷ B ≫ (α_ _ _ _).hom

private theorem paired_natural {X' Y' A' B' : C}
    (f : X ⊗ L ⟶ L ⊗ A) (g : Y ⊗ L ⟶ L ⊗ B)
    (f' : X' ⊗ L ⟶ L ⊗ A') (g' : Y' ⊗ L ⟶ L ⊗ B')
    (i : A ⟶ A') (j : B ⟶ B') (x : X ⟶ X') (y : Y ⟶ Y')
    (a : f ≫ L ◁ i = x ▷ L ≫ f') (b : g ≫ L ◁ j = y ▷ L ≫ g') :
    paired f g ≫ L ◁ (i ⊗ₘ j) = (x ⊗ₘ y) ▷ L ≫ paired f' g' := by
  unfold paired
  rw [MonoidalCategory.tensorHom_def' i j, MonoidalCategory.tensorHom_def' x y]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ g ⊗≫ (f ▷ B ≫ (L ⊗ A) ◁ j) ⊗≫ (L ◁ i) ▷ B' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (g ≫ L ◁ j) ⊗≫ (f ≫ L ◁ i) ▷ B' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ y) ▷ L ⊗≫ (X ◁ g' ≫ x ▷ (L ⊗ B')) ⊗≫ f' ▷ B' ⊗≫ 𝟙 _ := by
      rw [a,b]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable [ExactPairing L V]

/-- Contract the adjacent factors `V ⊗ L` in two presentations. -/
def contract (L V A B : C) [ExactPairing L V] :
    (L ⊗ (A ⊗ V)) ⊗ (L ⊗ (B ⊗ V)) ⟶ L ⊗ ((A ⊗ B) ⊗ V) :=
  (α_ _ _ _).hom ≫ L ◁ ((α_ _ _ _).hom ≫
    A ◁ ((α_ V L (B ⊗ V)).inv ≫ ε_ L V ▷ (B ⊗ V) ≫ (λ_ _).hom) ≫ (α_ A B V).inv)

private def bend (V : C) [ExactPairing L V] (f : X ⊗ L ⟶ L ⊗ A) : X ⟶ L ⊗ (A ⊗ V) :=
  tensorRightHomEquiv X L V _ f ≫ (α_ _ _ _).hom

private theorem bend_slide (m : X ⟶ Y) (f : Y ⊗ L ⟶ L ⊗ A) :
    bend V (m ▷ L ≫ f) = m ≫ bend V f := by
  unfold bend
  rw [← Category.assoc]
  congr 1
  apply (tensorRightHomEquiv _ L V _).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem bend_tensor (f : X ⊗ L ⟶ L ⊗ A) (g : Y ⊗ L ⟶ L ⊗ B) :
    (bend V f ⊗ₘ bend V g) ≫ contract L V A B = bend V (paired f g) := by
  have e := (tensorRightHomEquiv X L V (L ⊗ A)).symm_apply_apply f
  change tensorRightHomEquiv X L V _ f ▷ L ≫ (α_ _ V L).hom ≫
    (L ⊗ A) ◁ ε_ L V ≫ (ρ_ _).hom = f at e
  calc
    _ = 𝟙 _ ⊗≫ X ◁ bend V g ⊗≫
        (tensorRightHomEquiv X L V _ f ▷ L ≫ (α_ _ V L).hom ≫
          (L ⊗ A) ◁ ε_ L V ≫ (ρ_ _).hom) ▷ (B ⊗ V) ⊗≫ 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_def']
      unfold bend contract
      monoidal
    _ = _ := by
      rw [e]
      unfold bend paired
      dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
      monoidal

end

attribute [local instance] relativeFusion relativeFintype
variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))
local notation "T" g:max => act R g
variable (s : RelativeTranslation γ hf) (p : PivotalStructure C) {g : G} {V X : C}

omit [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
private theorem tensor_f {A B A' B' : R} (i : A ⟶ A') (j : B ⟶ B') :
    (i ⊗ₘ j).f = i.f ⊗ₘ j.f := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  rfl

/-- The tensorator intertwines ambient exchanges on each homogeneous object. -/
theorem test_tensor (hx : γ.component k C g X) (A B : R) :
    letI := s.tensorAction
    (μ (T g) A B).f ▷ X ≫ (s.test hx (A ⊗ B)).hom =
      paired (s.test hx A).hom (s.test hx B).hom := by
  let := s.tensorAction
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts A
  obtain ⟨W,⟨t⟩⟩ := γ.relativeRetracts B
  let m : Retract (A ⊗ B) ((J).obj (Z ⊗ W)) :=
    ⟨r.i ⊗ₘ t.i, r.r ⊗ₘ t.r, by
      rw [tensorHom_comp_tensorHom, r.retract, t.retract, tensorHom_id, id_whiskerRight]⟩
  have h : μ (T g) A B ≫ s.probe g m.i = s.probe g r.i ⊗ₘ s.probe g t.i := by
    rw [s.probe_tensor g r.i t.i, Functor.Monoidal.μ_δ_assoc]
  apply (cancel_mono ((m.map ((U) ⋙ tensorLeft X)).i)).mp
  change _ ≫ X ◁ m.i.f = _ ≫ X ◁ m.i.f
  rw [Category.assoc, s.test_inclusion hx m.i, ← comp_whiskerRight_assoc]
  have e := congrArg RelativeCenter.Hom.f h
  rw [tensor_f] at e
  change (μ (T g) A B).f ≫ ((T g).map m.i ≫ (s.u g (Z ⊗ W)).hom).f = _ at e
  change _ ▷ X ≫ _ = _ ≫ X ◁ (r.i ⊗ₘ t.i).f
  rw [tensor_f]
  erw [e]
  exact (paired_natural _ _ _ _ _ _ _ _ (s.test_inclusion hx r.i)
    (s.test_inclusion hx t.i)).symm

/-- Restrict the tensorator to the presentation of each factor. -/
theorem inclusion_tensor (hv : γ.component k C g V) (A B : R) :
    letI := s.tensorAction
    letI := p
    letI := ChosenPivotal.leftDualPairing V
    (s.inclusion p hv A ⊗ₘ s.inclusion p hv B) ≫ contract (Vᘁ : C) V A.1 B.1 =
      (μ (T g⁻¹) A B).f ≫ s.inclusion p hv (A ⊗ B) := by
  let := s.tensorAction
  let := p
  let := ChosenPivotal.leftDualPairing V
  have e := bend_tensor (V := V) (s.test (γ.rightDual_support hv) A).hom
    (s.test (γ.rightDual_support hv) B).hom
  have d (Y : R) : bend V (s.test (γ.rightDual_support hv) Y).hom = s.inclusion p hv Y := by
    dsimp only [bend, inclusion, tensorRightHomEquiv, Equiv.coe_fn_mk]
    simp only [Category.assoc]
    rfl
  rw [d, d, ← s.test_tensor] at e
  rw [e, ← d]
  exact bend_slide _ _

/-- The action tensorator contracts the two adjacent dual factors. -/
theorem tensorator_eq (hp : p.IsSpherical) (hv : γ.component k C g V)
    (hd : p.scalarDim k V ≠ 0) (A B : R) :
    letI := s.tensorAction
    letI := p
    letI := ChosenPivotal.leftDualPairing V
    (μ (T g⁻¹) A B).f = (s.inclusion p hv A ⊗ₘ s.inclusion p hv B) ≫
      contract (Vᘁ : C) V A.1 B.1 ≫ s.projection p hv (A ⊗ B) := by
  let := s.tensorAction
  let := p
  let := ChosenPivotal.leftDualPairing V
  rw [← Category.assoc, s.inclusion_tensor, Category.assoc,
    s.inclusion_projection p hp hv hd, Category.comp_id]

/-- The unit of translation is induced by the pivotal cup. -/
theorem unit_eq (hp : p.IsSpherical) (hv : γ.component k C g V)
    (hd : p.scalarDim k V ≠ 0) :
    letI := s.tensorAction
    (ε (T g⁻¹)).f =
      rotationCup p V ≫ (Vᘁ : C) ◁ (λ_ V).inv ≫ s.projection p hv (𝟙_ R) := by
  let := s.tensorAction
  have m : (ε (T g⁻¹)).f ≫ (s.u g⁻¹ (𝟙_ (Center C))).hom.f = 𝟙 _ :=
    congrArg RelativeCenter.Hom.f (Functor.Monoidal.ε_η (T g⁻¹))
  have h : (ε (T g⁻¹)).f ≫ s.inclusion p hv (𝟙_ R) =
      rotationCup p V ≫ (Vᘁ : C) ◁ (λ_ V).inv := by
    unfold inclusion
    erw [s.test_restrict (γ.rightDual_support hv) (𝟙_ (Center C)), Center.tensorUnit_β]
    simp only [Iso.trans_hom, Iso.symm_hom]
    let E := ((T g⁻¹).obj (𝟙_ R)).1
    let c : 𝟙_ C ⟶ E := (ε (T g⁻¹)).f
    let d : E ⟶ 𝟙_ C := (s.u g⁻¹ (𝟙_ (Center C))).hom.f
    change c ≫ (ρ_ E).inv ≫ E ◁ rotationCup p V ≫ (α_ E _ _).inv ≫
      (d ▷ (Vᘁ : C) ≫ (λ_ _).hom ≫ (ρ_ _).inv) ▷ V ≫ (α_ _ (𝟙_ C) _).hom = _
    change c ≫ d = 𝟙 (𝟙_ C) at m
    calc
      _ = c ⊗≫ (E ◁ rotationCup p V ≫ d ▷ ((Vᘁ : C) ⊗ V)) ⊗≫
          𝟙 ((Vᘁ : C) ⊗ ((𝟙_ C) ⊗ V)) := by monoidal
      _ = (c ≫ d) ⊗≫ rotationCup p V ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [m]; monoidal
  rw [← Category.assoc, ← h, Category.assoc, s.inclusion_projection p hp hv hd, Category.comp_id]

end CatLib.FusionGrading.RelativeTranslation
