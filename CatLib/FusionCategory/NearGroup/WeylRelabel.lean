/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:41:42 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Relabel
public import CatLib.FusionCategory.NearGroup.ScalarEquations

/-! # Reindexing a Weyl basis under a group automorphism -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I M G D : Type} [AddCommGroup G] (coord : G × D ≃ M) (f : G ≃+ G)

/-- Permute the character index of every slot while fixing its multiplicity index. -/
def permuteSlots : Equiv.Perm M :=
  coord.symm.trans ((f.toEquiv.prodCongr (Equiv.refl D)).trans coord)

theorem permuteSlots_apply (i : G) (d : D) :
    permuteSlots coord f (coord (i,d)) = coord (f i,d) := by
  simp [permuteSlots]

variable [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)

set_option quotPrecheck false
local notation "π" => permuteSlots coord f
local notation "T" => S.permute f (π) R

variable {S R coord}

theorem WeylForm.permute (h : S.WeylForm R coord) :
    S.WeylForm (T) coord := by
  refine ⟨h.toNormal.permute S f (π),?_,?_,?_⟩
  · intro a row
    apply f.injective
    rw [map_zero]
    apply h.separates
    intro b
    obtain ⟨b,rfl⟩ := f.surjective b
    rw [← S.permute_gXg f (π)]
    exact row b
  · intro a
    ext i j
    obtain ⟨⟨g,d⟩,rfl⟩ := coord.surjective i
    obtain ⟨⟨g',d'⟩,rfl⟩ := coord.surjective j
    simp [S.permute_left,S.permute_gXg,h.left,Matrix.diagonal_apply,permuteSlots_apply]
  · intro a
    ext i j
    obtain ⟨⟨g,d⟩,rfl⟩ := coord.surjective i
    obtain ⟨⟨g',d'⟩,rfl⟩ := coord.surjective j
    simp [S.permute_middle,h.middle,shift_apply,permuteSlots_apply,← map_sub]

variable (S R coord) [Unique D]

theorem permute_scalars : S.scalars (T) coord = (S.scalars R coord).comap f := by
  apply Scalars.ext
  · exact S.permute_gXg f (π) R
  · intro i
    simp [scalars,phaseAction,block_apply,S.permute_right,permuteSlots_apply,Scalars.comap]
  · simp [scalars,baseRotation,block_apply,S.permute_rotation,permuteSlots_apply,Scalars.comap]
  · simp [scalars,S.permute_cross,Scalars.comap]
  · intro i
    simp [scalars,reducedCore,S.permute_core,permuteSlots_apply,Scalars.comap]

end CatLib.FusionMultiplicity.NearGroup
