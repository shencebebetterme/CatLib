/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:38:42 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeBraiding
public import CatLib.FusionCategory.Grading.RelativeExtension
public import CatLib.TensorCategory.BraidedAutoequivalence

/-!
# Recovering the ordinary center by equivariantization

Gelaki–Naidu–Nikshych, Theorem 3.5. The paper writes half-braidings as
`X ⊗ Z ⟶ Z ⊗ X`. Mathlib stores `Z ⊗ X ⟶ X ⊗ Z`, so in that notation
the paper's braiding on the ordinary center is the reverse braiding.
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
    {hf : γ.IsFaithful} [CharZero k] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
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

attribute [local instance] relativeFusion relativeFintype

/-- After the equivariance map, the crossing is precisely the given
half-braiding on every relative object, without a homogeneity condition. -/
theorem gauged_exchange (X : R) (Z : Center C) :
    letI := s.tensorAction
    (s.crossing.exchange X (s.comparison.obj Z)).hom = (b X Z).hom := by
  let := s.tensorAction
  apply Semisimple.map_ext_simple (tensorRight (s.comparison.obj Z).obj)
    (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  change f ▷ (s.comparison.obj Z).obj ≫ _ = f ▷ ((J).obj Z) ≫ _
  rw [s.crossing.exchange_left, s.crossing.exchange_rep, CrossedBraiding.withIso_hom,
    RelativeCenter.exchange_natural]
  exact congrArg (· ≫ ((J).obj Z) ◁ f)
    (s.cross_restrict (X := i.rep) ((γ.relativeGrading_component _ _).mp
      ((γ.relativeGrading.component_simple_rep _ i).mpr rfl)) Z)

/-- The comparison preserves braiding with the convention of equation (1). -/
@[instance_reducible] def comparisonBraided :
    letI := s.tensorAction
    letI := s.crossing.gauging
    letI := reverseBraiding (Center C)
    s.comparison.Braided := by
  letI := s.tensorAction
  letI := s.crossing.gauging
  have h (X Y : Center C) :
      (𝟙 ((J).obj X ⊗ (J).obj Y)) ≫ (J).map (β_ Y X).inv =
        (s.crossing.exchange ((J).obj X) (s.comparison.obj Y)).hom ≫
          𝟙 ((J).obj Y ⊗ (J).obj X) := by
    erw [Category.id_comp, Category.comp_id, s.gauged_exchange, exchange_restrict]
  letI := reverseBraiding (Center C)
  refine { s.comparisonMonoidal with braided := ?_ }
  intro X Y
  exact EquivariantObject.Hom.ext (h X Y)

/-- The forward equivalence in restriction direction. The inverse extends
a half-braiding using the equivariance maps, as in `centralObject`. -/
def braidedComparison :
    letI := s.tensorAction
    letI := s.crossing.gauging
    letI := reverseBraiding (Center C)
    LinearBraidedEquivalence k (Center C) E := by
  letI := s.tensorAction
  letI := s.crossing.gauging
  letI := reverseBraiding (Center C)
  refine {
    equiv := s.comparison.asEquivalence
    braided := s.comparisonBraided
    additive := ?_
    linear := ?_ }
  · exact ⟨rfl⟩
  · exact ⟨fun _ _ => rfl⟩

end RelativeTranslation

variable (γ) (hf : γ.IsFaithful)
attribute [local instance] relativeFusion relativeFintype

/-- Gelaki–Naidu–Nikshych, Theorem 3.5, in the direction of (26).
Both the action and the gauged braiding are obtained from the grading. -/
def relativeCenterEquivalence :
    letI := γ.relativeAction hf
    letI := (γ.relativeTranslation hf).tensorAction
    letI := (γ.relativeCenterCrossing hf).gauging
    letI := reverseBraiding (Center C)
    LinearBraidedEquivalence k (EquivariantObject G R) (Center C) := by
  letI := γ.relativeAction hf
  letI := (γ.relativeTranslation hf).tensorAction
  letI := (γ.relativeCenterCrossing hf).gauging
  letI := reverseBraiding (Center C)
  exact (γ.relativeTranslation hf).braidedComparison.symm

end CatLib.FusionGrading
