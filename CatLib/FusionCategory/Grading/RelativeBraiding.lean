/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:37:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeEquivariance

/-!
# The braided crossed structure on the relative center

For a faithful grading, the relative center over the neutral component
is a braided `G`-crossed fusion category (Gelaki–Naidu–Nikshych, Theorem 3.3).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
open CategoricalGroupAction Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace RelativeTranslation
variable (s : RelativeTranslation γ hf)
local notation "T" g:max => act R g
local notation "E" => EquivariantObject G R
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))
local notation "b" => RelativeCenter.exchange (ObjectProperty.ι (γ.component k C 1))
variable {g h : G} {X Y Z X' Y' : RelativeCenter (γ.component k C 1).ι}
    {V W : Center C}

theorem unit_right (hx : γ.component k C g X.1) :
    letI := s.tensorAction
    (s.cross hx (𝟙_ R)).hom ≫ η (T g) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by
  let := s.tensorAction
  refine (s.cross_restrict hx (𝟙_ (Center C))).trans ?_
  apply RelativeCenter.Hom.ext
  change ((𝟙_ (Center C)).2.β X.1).inv = (ρ_ X.1).hom ≫ (λ_ X.1).inv
  rw [Center.tensorUnit_β]
  rfl

theorem unit_left (Y : R) :
    (s.cross (X := 𝟙_ R) (P).prop_unit Y).hom ≫ (oneIso G R).hom.app Y ▷ (𝟙_ R) =
      (λ_ Y).hom ≫ (ρ_ Y).inv := by
  apply (cancel_epi (s.cross (X := 𝟙_ R) (P).prop_unit Y).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply RelativeCenter.Hom.ext
  change ((oneIso G R).hom.app Y).f ▷ (𝟙_ C) =
    (s.test (P).prop_unit Y).hom ≫ (λ_ Y.1).hom ≫ (ρ_ Y.1).inv
  have u := Y.2.unit
  change _ ≫ 𝟙 (𝟙_ C) ▷ Y.1 = Y.1 ◁ 𝟙 (𝟙_ C) ≫ _ at u
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp] at u
  erw [s.test_neutral, u]
  simp

attribute [local instance] relativeFusion relativeFintype

/-- The crossed braiding using a realization of the translation functors. -/
@[instance_reducible] def crossing :
    letI := s.tensorAction
    CrossedBraiding γ.relativeGrading := by
  letI := s.tensorAction
  refine {
    translate := fun h _ _ hx => s.translate_relative h hx
    cross := fun {_ X} hx Y => s.cross (X := X) ((γ.relativeGrading_component _ _).mp hx) Y
    naturality_left := fun hx hx' f Y => s.cross_left _ _ f Y
    naturality_right := fun hx f => s.cross_right _ f
    equivariance := fun h {_ _} hx Y => s.equivariance h _ Y
    hexagon_forward := fun hx Y Z => s.forward _ Y Z
    hexagon_reverse := fun hx hy Z => s.reverse _ _ Z
    unit_right := fun hx => s.unit_right _
    unit_left := s.unit_left }

end RelativeTranslation

variable (γ) (hf : γ.IsFaithful)
attribute [local instance] relativeFusion relativeFintype

/-- Gelaki–Naidu–Nikshych, Theorem 3.3. The action, tensorators and
crossings are all constructed from the faithful grading. -/
def relativeCenterCrossing :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    CrossedBraiding γ.relativeGrading := by
  letI := γ.relativeAction hf
  exact (γ.relativeTranslation hf).crossing

end CatLib.FusionGrading
