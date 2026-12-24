/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:41:58 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Functor
public import CatLib.TensorCategory.Center.Bimodule.Braided
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Checking the middle insertion on epimorphic covers

It suffices to test the hexagon on objects from which every object
admits an epimorphism. Tensor translations preserve epimorphisms
because they preserve pushouts.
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

/-- Enough objects on which middle unit insertions are monic. -/
def UnitCovers (A : C) [MonObj A] : Prop :=
  ∀ X : C, ∃ (T : C) (p : T ⟶ X), Epi p ∧ ∀ Y : C, Mono (T ◁ insertLeft A Y)

omit [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] in
theorem MiddleMono.covers (m : MiddleMono A) : UnitCovers A :=
  fun X => ⟨X, 𝟙 X, inferInstance, m X⟩

variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]
variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]
variable (P : Center (Modules A))

theorem recovered_product_cover (m : UnitCovers A) (X Y : C) :
    recovered P (X ⊗ Y) =
      (α_ (fixed P) X Y).inv ≫ recovered P X ▷ Y ≫ (α_ X (fixed P) Y).hom ≫
        X ◁ recovered P Y ≫ (α_ X Y (fixed P)).inv := by
  obtain ⟨T, p, hp, h⟩ := m X
  have : Epi (p ▷ Y) := (tensorRight Y).map_epi p
  have : Epi (fixed P ◁ p ▷ Y) := (tensorLeft (fixed P)).map_epi (p ▷ Y)
  apply (cancel_epi (fixed P ◁ p ▷ Y)).mp
  rw [recovered_natural, recovered_product P T Y (h _),
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, recovered_natural,
    comp_whiskerRight, assoc (recovered P T ▷ Y), associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [assoc, associator_inv_naturality_left]

/-- Recover the central object from the weaker test on a covering class. -/
def descendOfCovers (m : UnitCovers A) : Center C :=
  ⟨fixed P, {
    β := fun X => asIso (recovered P X)
    naturality := fun f => recovered_natural P f
    monoidal := recovered_product_cover P m }⟩

theorem covers_present (m : UnitCovers A) :
    Presents (descendOfCovers P m) P (inclusion P) where
  free := fixed_right P
  crossing := recovered_swap P

variable (A)

/-- The comparison with bimodules when the unit is tested just on
epimorphic covers. -/
def coverEquivalence (m : UnitCovers A) :
    BraidedEquivalence (Center C) (Center (Modules A)) := by
  let : (inductionFunctor A).IsEquivalence := {
    faithful := (fullyFaithfulFlat A).faithful
    full := (fullyFaithfulFlat A).full
    essSurj := ⟨fun P => ⟨descendOfCovers P m, ⟨(induction_presents A _).iso
      (covers_present P m)⟩⟩⟩ }
  exact { equiv := (inductionFunctor A).asEquivalence, braided := braided A }

end CatLib.BimoduleCenter
