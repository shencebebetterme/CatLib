/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:31:21 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Induction
public import CatLib.TensorCategory.Center.Bimodule.Restriction
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The functor on centers and faithful flat descent

Tensoring by the algebra defines the functor before imposing any
flatness. The two parts of the equivalence are proved separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable (A)

/-- Adjoin the algebra on the right, crossing it through the generators
for the left action, and descend crossings along the balancing maps. -/
def inductionFunctor : Center C ⥤ Center (Modules A) where
  obj := induce A
  map {Z W} := (induction_presents A Z).lift (induction_presents A W)
  map_id Z := by
    apply (induction_presents A Z).ext
    erw [(induction_presents A Z).lift_generator, Center.id_f, id_comp]
    exact (comp_id _).symm
  map_comp {Z W V} f g := by
    apply (induction_presents A Z).ext
    erw [(induction_presents A Z).lift_generator, Center.comp_f, assoc, Center.comp_f,
      Bimod.comp_hom, (induction_presents A Z).lift_generator_assoc,
      (induction_presents A W).lift_generator]

variable {Z W : Center C}

@[reassoc] theorem map_generator (f : Z ⟶ W) :
    generator A Z ≫ ((inductionFunctor A).map f).f.hom = f.f ≫ generator A W :=
  (induction_presents A Z).lift_generator (induction_presents A W) f

/-- On underlying morphisms induction is right tensoring. -/
theorem map_eq (f : Z ⟶ W) :
    ((inductionFunctor A).map f).f.hom = f.f ▷ A := by
  have e := (induction_presents A Z).extension_right (Q := induce A W) (j := generator A W) f
  change rightLift (inducedModule A Z) (generator A Z) ≫ ((inductionFunctor A).map f).f.hom =
    f.f ▷ A ≫ rightLift (inducedModule A W) (generator A W) at e
  rw [generator_right, generator_right, id_comp, comp_id] at e
  exact e

variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]

def fullyFaithfulOfMono (m : ∀ Z : Center C, ∀ X : C, Mono (X ◁ generator A Z))
    : (inductionFunctor A).FullyFaithful where
  preimage {Z W} := (induction_presents A Z).restrict (induction_presents A W) (m W)
  preimage_map {Z W} f :=
    ((induction_presents A Z).homEquiv (induction_presents A W) (m W)).symm_apply_apply f
  map_preimage {Z W} f :=
    ((induction_presents A Z).homEquiv (induction_presents A W) (m W)).apply_symm_apply f

/-- Faithful flatness on the left and purity of the unit between
two factors suffice for full faithfulness. -/
def fullyFaithful (m : MiddleMono A) : (inductionFunctor A).FullyFaithful :=
  fullyFaithfulOfMono A (fun Z => (induction_presents A Z).whisker_mono m)

variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]

/-- With faithful flatness on both sides the coinvariant equalizer
already detects morphisms. No middle unit hypothesis is needed. -/
def fullyFaithfulFlat : (inductionFunctor A).FullyFaithful :=
  fullyFaithfulOfMono A (fun Z X => by
    let h := induction_presents A Z
    have e : Mono (X ◁ h.toFixed ≫ X ◁ inclusion (induce A Z)) := by infer_instance
    rw [← whiskerLeft_comp, h.toFixed_inclusion] at e
    exact e)

/-- The comparison isomorphism is determined on the coinvariant generators. -/
def comparison (m : MiddleMono A) (P : Center (Modules A)) :
    (inductionFunctor A).obj (descend P m) ≅ P :=
  (induction_presents A (descend P m)).iso (descent_presents P m)

@[reassoc] theorem comparison_generator (m : MiddleMono A) (P : Center (Modules A)) :
    generator A (descend P m) ≫ (comparison A m P).hom.f.hom = inclusion P := by
  exact ((induction_presents A (descend P m)).lift_generator (descent_presents P m)
    (𝟙 _)).trans (id_comp _)

/-- Schauenburg's equivalence of centers at the level of categories. -/
theorem isEquivalence (m : MiddleMono A) : (inductionFunctor A).IsEquivalence where
  faithful := (fullyFaithful A m).faithful
  full := (fullyFaithful A m).full
  essSurj := ⟨fun P => ⟨descend P m, ⟨comparison A m P⟩⟩⟩

end CatLib.BimoduleCenter
