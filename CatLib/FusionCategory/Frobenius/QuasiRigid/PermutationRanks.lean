/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:45:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.PermutationInvariants

/-! # Comparing ranks on finite actions and on stabilizers

First use the regular action to recover the dimension fixed by inertia on a finite cover. Then test a coset action to detect when particular elements fix that space.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open Module LinearMap Filter Topology
variable {G F V X : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V] [MulAction F X]

namespace permutationTwist
variable (f : G →* F) (ρ : Representation ℂ G V) (I : Subgroup G)

variable (X)

theorem saturated_of_onto (a : Surjective (evaluate X f ρ I)) : Saturated X f ρ I := by
  intro g hg x hx v hv
  obtain ⟨t,ht,d⟩ := transport f I x
  have e : ρ t⁻¹ v ∈ localFixed f ρ I := by
    apply (local_iff _ _ _).mpr
    intro y hy b
    have h := (local_iff f ρ I).mp hv (t*y*t⁻¹)
      (I.mul_mem (I.mul_mem ht hy) (I.inv_mem ht)) (by rw [map_mul,map_mul,b,mul_one,map_inv,mul_inv_cancel])
    have a := congrArg (ρ t⁻¹) h
    rw [← End.mul_apply,← map_mul,mul_assoc t y,inv_mul_cancel_left] at a
    rwa [← End.mul_apply,← map_mul]
  obtain ⟨u,k⟩ := a (fun _ => ⟨_,e⟩)
  have z : u.val (orbit f I x).out = ρ t⁻¹ v := congrArg Subtype.val (congrFun k _)
  have p := (fixed_iff _ _ _).mp u.2 t ht (orbit f I x).out
  rw [d,z,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply] at p
  rw [p,(fixed_iff _ _ _).mp u.2 g hg,hx]

variable [Finite X] [FiniteDimensional ℂ V]

theorem capacity :
    finrank ℂ (Class f I X → localFixed f ρ I) =
      Nat.card (Class f I X) * finrank ℂ (localFixed f ρ I) := by
  let := Fintype.ofFinite (Class f I X)
  rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem rank_eq :
    finrank ℂ (fixed f ρ I X) = Nat.card (Class f I X) * finrank ℂ (localFixed f ρ I) ↔
    Saturated X f ρ I := by
  rw [← capacity]
  constructor
  · intro e
    exact saturated_of_onto X f ρ I
      ((injective_iff_surjective_of_finrank_eq_finrank e).mp (injective X f ρ I))
  intro h
  exact (LinearEquiv.ofBijective _ ⟨injective X f ρ I,onto X f ρ I h⟩).finrank_eq

omit [Finite X] [FiniteDimensional ℂ V] in
theorem regular : Saturated F f ρ I := by
  intro g hg x e v hv
  apply (local_iff _ _ _).mp hv g hg
  exact mul_right_cancel (show f g * x = 1 * x by rw [one_mul]; exact e)

variable {f ρ I} {τ : Representation ℂ G V}
omit [Finite X] in
theorem kernel_rank [Finite F]
    (e : finrank ℂ (fixed f ρ I F) = finrank ℂ (fixed f τ I F)) :
    finrank ℂ (localFixed f ρ I) = finrank ℂ (localFixed f τ I) := by
  rw [(rank_eq F f ρ I).mpr (regular f ρ I),(rank_eq F f τ I).mpr (regular f τ I)] at e
  have : Nonempty (Class f I F) := ⟨orbit f I (1 : F)⟩
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos e

theorem transfer [Finite F]
    (e : finrank ℂ (fixed f ρ I F) = finrank ℂ (fixed f τ I F))
    (d : finrank ℂ (fixed f ρ I X) = finrank ℂ (fixed f τ I X))
    (s : Saturated X f ρ I) : Saturated X f τ I := by
  rw [← rank_eq,← d,← kernel_rank e]
  exact (rank_eq X f ρ I).mpr s

end permutationTwist

end CatLib.Frobenius.External.Companion
