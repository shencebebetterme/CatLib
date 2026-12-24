/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:25:21 +08:00
-/
module

public import CatLib.FusionCategory.Center.CentralWord
public import CatLib.LinearAlgebra.TensorMoments

/-! # The operator and trace forms of spherical averaging

Etingof, Nikshych and Ostrik, Corollary 4.4. We let the fusion ring
act on maps to the unit. In this convention the moment operator is
the transpose composite φ*ψ. Its matrix coefficients are the pairings
of the images of φ and ψ from Proposition 4.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Semisimple InducedUnit GrothendieckRing PiTensorProduct
open scoped Classical TensorProduct
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {J : Type*} {C : Type*} [Category* C] [FusionCategory ℂ C]
variable (p : PivotalStructure C)

section
variable [Fintype (SimpleClass C)]

def functionalAction (Z : Center C) :
    GrothendieckRing C →+* Module.End ℂ (Z.1 ⟶ 𝟙_ C) :=
  (functionalEquiv Z).conjRingEquiv.toRingHom.comp (transferRepresentation p Z)

theorem functionalAction_of (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) (X : C) :
    functionalAction p Z (of X) f = transfer p X Z f := by
  change functionalEquiv Z (transferRepresentation p Z (of X) ((functionalEquiv Z).symm f)) = _
  rw [transferRepresentation_of,functionalEquiv_transfer,LinearEquiv.apply_symm_apply]

end

variable [Fintype J] (Z : J → Center C) (l : List J) (nd : l.Nodup) (all : ∀ j, j ∈ l)

local instance centralUnitSimple : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit ℂ

def centralComposition (nd : l.Nodup) (all : ∀ j, j ∈ l) :
    (⨂[ℂ] j, (Z j).1 ⟶ 𝟙_ C) →ₗ[ℂ] Module.Dual ℂ (⨂[ℂ] j, 𝟙_ C ⟶ (Z j).1) :=
  (centralVectors Z l nd all).dualMap.comp
    ((simplePairing ℂ (𝟙_ (Center C)) (word Z l)).comp (centralFunctionals Z l nd all))

def momentOperator (nd : l.Nodup) (all : ∀ j, j ∈ l) :
    Module.End ℂ (⨂[ℂ] j, (Z j).1 ⟶ 𝟙_ C) :=
  TensorMoments.operator (fun j => vectorEquiv (Z j).1) (centralComposition Z l nd all)

theorem momentOperator_pair (x : ⨂[ℂ] j, (Z j).1 ⟶ 𝟙_ C) (y : ⨂[ℂ] j, 𝟙_ C ⟶ (Z j).1) :
    TensorMoments.pairing (fun j => vectorEquiv (Z j).1) y (momentOperator Z l nd all x) =
      pair (centralVectors Z l nd all y) (centralFunctionals Z l nd all x) :=
  TensorMoments.operator_apply _ _ _ _

variable [Fintype (SimpleClass C)] (hs : p.IsSpherical)
local notation "G" => (∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)
include hs

theorem spherical_operator :
    ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 •
      PiTensorProduct.map (fun j => (pivotalDimension ℂ p i.rep)⁻¹ • functionalAction p (Z j) (of i.rep)) =
    G • momentOperator Z l nd all := by
  apply TensorMoments.of_coefficients (fun j => vectorEquiv (Z j).1)
    (fun i : SimpleClass C => pivotalDimension ℂ p i.rep)
    (fun i j => functionalAction p (Z j) (of i.rep))
  intro u f
  simp only [vectorEquiv_apply,functionalAction_of,momentOperator_pair]
  exact spherical_moment Z l nd all p hs u f

/-- The spherical character formula, with arbitrary elements inserted
in all the trace factors. -/
theorem spherical_character_moment (a : J → GrothendieckRing C) :
    ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 *
      ∏ j, LinearMap.trace ℂ _ (functionalAction p (Z j) (a j * of i.rep)) /
        pivotalDimension ℂ p i.rep =
    G * LinearMap.trace ℂ _ (momentOperator Z l nd all *
      PiTensorProduct.map (fun j => functionalAction p (Z j) (a j))) := by
  simp only [map_mul]
  exact TensorMoments.trace (fun i : SimpleClass C => pivotalDimension ℂ p i.rep)
    (fun i j => functionalAction p (Z j) (of i.rep)) _ _ (spherical_operator p Z l nd all hs)
    (fun j => functionalAction p (Z j) (a j))

end CatLib.FusionCenter
