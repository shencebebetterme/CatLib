/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:59:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RegularTwist

/-! # Invariant ranks of regular twists at a single puncture

A lower bound on the image of inertia gives an upper bound on the rank of the twisted invariants, normalized by the order of the finite group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap
variable {G F V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
namespace regularTwist
variable (f : G →* F) (ρ : Representation ℂ G V) (I : Subgroup G)

/-- When inertia is trivial on the cover, its invariants are independent
in each of the copies of the original representation. -/
def trivialCover (e : I ≤ f.ker) :
    fixed f ρ I ≃ₗ[ℂ] (F → (pull ρ I.subtype).invariants) where
  toFun u x := ⟨u.val x,by
    rw [Representation.mem_invariants]
    intro g
    have t := invariant f ρ I u x g.property
    rwa [show f g.val = 1 from e g.2,mul_one] at t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun x => (v x).val,by
    rw [fixed,Representation.mem_invariants]
    intro g
    funext x
    change ρ g.val (v (x * f g.val)).val = (v x).val
    rw [show f g.val = 1 from e g.2,mul_one]
    exact ((pull ρ I.subtype).mem_invariants _).mp (v x).property g⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite F] [FiniteDimensional ℂ V]

theorem rank_trivial (e : I ≤ f.ker) :
    finrank ℂ (fixed f ρ I) = Nat.card F * finrank ℂ (pull ρ I.subtype).invariants := by
  let := Fintype.ofFinite F
  rw [(trivialCover f ρ I e).finrank_eq,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Nat.card_eq_fintype_card]

theorem rank_bound :
    Nat.card (I.map f) * finrank ℂ (fixed f ρ I) ≤ Nat.card F * finrank ℂ V := by
  have u : finrank ℂ ((F ⧸ I.map f) → V) = (I.map f).index * finrank ℂ V := by
    let := Fintype.ofFinite (F ⧸ I.map f)
    rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  apply (Nat.mul_le_mul_left _ (rank_le f ρ I)).trans
  rw [u,← mul_assoc,Subgroup.card_mul_index]

end regularTwist

end CatLib.Frobenius.External.Companion
