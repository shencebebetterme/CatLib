/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:33:33 +08:00
-/
module

public import CatLib.TensorCategory.Center.TransportSquare

/-! # The Picard crossed module of a braided finite tensor category -/

@[expose] public section
noncomputable section
namespace CatLib.PicardClasses
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open BraidedAutEquivClass BraidedCategory
universe u v
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [FiniteTensorCategory k C] [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)

/-- The pointwise stabilizers of the positive and negative sections
centralize one another in the braided autoequivalence group of the center. -/
theorem stabilizers_commute :
    ∀ x ∈ trivialOn k (N), ∀ y ∈ trivialOn k (P), Commute x y := by
  intro x hx y hy
  obtain ⟨M,r⟩ := PicardModule.positiveSymmetry_surjective (⟨y,hy⟩ : trivialOn k (P))
  have t : (of M.morita.transport)⁻¹ = y := congrArg Subtype.val r
  rw [← t]
  obtain ⟨K,rfl,h⟩ := hx
  exact (SectionTransport.commute M K ((mem_trivialOn _ _ _).mpr h)).inv_right

/-- The Peiffer identity for the action by conjugation of center symmetries. -/
theorem positive_peiffer (m n : PicardClasses k C) :
    positiveAction k C (positiveBoundary k C m) n = m * n * m⁻¹ :=
  peiffer_of_commute k C (stabilizers_commute k C) m n

/-- The right-to-left transport convention for the Picard crossed module.
The proof uses no choice of balancing. -/
def crossedModule : CrossedModule (PicardClasses k C) (BraidedAutEquivClass k C) where
  boundary := positiveBoundary k C
  action := positiveAction k C
  equivariant := positive_equivariant k C
  peiffer := positive_peiffer k C

/-- When a twist exists the boundary is also computed by comparing
positive and negative induction. -/
theorem crossedModule_boundary (t : BraidingTwist C) :
    (crossedModule k C).boundary = boundary k C := by
  ext m
  exact PositiveAction.class_boundary_eq t m


/-- Restriction to the negative section, with the action induced on the center. -/
def stabilizerModule : CrossedModule (trivialOn k (P)) (BraidedAutEquivClass k C) where
  boundary := restrictionHom k C
  action := restrictionAction k C
  equivariant := restriction_equivariant k C
  peiffer m n := by
    obtain ⟨x,rfl⟩ := (positiveIso k C).surjective m
    obtain ⟨y,rfl⟩ := (positiveIso k C).surjective n
    rw [← positiveAction_apply]
    change positiveIso k C (positiveAction k C (positiveBoundary k C x) y) = _
    rw [positive_peiffer,map_mul,map_mul,map_inv]

/-- Corollary 4.8 on exact module classes. -/
def stabilizerIso : CrossedModule.IsoOver (crossedModule k C) (stabilizerModule k C) where
  toMulEquiv := positiveIso k C
  boundary _ := rfl
  action := positiveAction_apply k C

end CatLib.PicardClasses
