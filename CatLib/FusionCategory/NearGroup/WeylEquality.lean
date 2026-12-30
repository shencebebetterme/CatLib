/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:34:08 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.CoreForm
public import CatLib.FusionCategory.NearGroup.Reconstruction

/-! # Equality of near-group associators in Weyl form -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

variable {D : Type} [Fintype D] [Fintype G] {coord : G × D ≃ M}
  {S R} {T : N.Recoupling ℂ}

/-- The vacuum together with the reduced action, rotation, pairing
and core determines the entire Weyl-form associator. In particular
the copairing is determined and is not an extra parameter. -/
theorem WeylForm.ext (h : S.WeylForm R coord) (g : S.WeylForm T coord)
    (vac : S.cross R 0 0 ≠ 0) (t : S.cross R 0 0 = S.cross T 0 0)
    (β : S.gXg R = S.gXg T)
    (A : S.phaseAction R coord = S.phaseAction T coord)
    (J : S.baseRotation R coord = S.baseRotation T coord)
    (W : S.pairingForm R coord = S.pairingForm T coord)
    (Z : S.reducedCore R coord = S.reducedCore T coord) : R = T := by
  have w : S.cross T 0 0 ≠ 0 := t ▸ vac
  have V : S.cupForm R coord = S.cupForm T coord := by
    obtain ⟨v₁,v₂,_⟩ := h.reduced_units vac
    apply v₂.mul_right_inj.mp
    apply v₁.mul_left_inj.mp
    rw [h.reduced_product vac,J,W,g.reduced_product w,t]
  refine h.toNormal.ext g.toNormal vac w ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b
    rw [β]
  · intro a
    rw [h.left,g.left,β]
  · intro a
    rw [h.middle,g.middle]
  · intro a
    apply block_ext coord
    intro i j
    rw [h.right_block,g.right_block,β,A]
  · intro a
    apply block_ext coord
    intro i j
    rw [h.rotation_block vac,g.rotation_block w,β,A,J]
  · intro a b
    rw [h.cross_block,g.cross_block,β,t]
  · intro a
    apply block_ext coord
    intro i j
    rw [h.cup_block vac,g.cup_block w,β,V]
  · intro a
    apply block_ext coord
    intro i j
    rw [h.cap_block vac,g.cap_block w,A,W]
  · intro i j r l
    obtain ⟨⟨i,d⟩,rfl⟩ := coord.surjective i
    obtain ⟨⟨j,e⟩,rfl⟩ := coord.surjective j
    obtain ⟨⟨r,f⟩,rfl⟩ := coord.surjective r
    obtain ⟨⟨l,p⟩,rfl⟩ := coord.surjective l
    rw [h.core_block,g.core_block,β,A,Z]

end CatLib.FusionMultiplicity.NearGroup
