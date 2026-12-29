/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:50:48 +08:00
-/
module

public import CatLib.Models.Ising.ChargeSign
public import CatLib.FusionCategory.ModularExtension.Sixteen.KitaevIndices

/-! # Ising categories indexed by odd residues modulo sixteen

Kitaev's exchange and associator signs index actual categories. The
associator sign `(-1)^((n²-1)/8)` recovers the tensor class. Each sign
occurs on exactly four braided classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open TensorCategory Sixteen.Kitaev
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

/-- Positive spin twist at the odd index `n`. -/
def indexed (n : ℤ) (odd : Odd n) : Charge := by
  have h := triple_mem odd
  unfold triple at h
  exact ⟨phase n,(phase_data h).1⟩

theorem indexed_val (n : ℤ) (odd : Odd n) : (indexed n odd : ℂ) = ζ ^ n :=
  HalfCharges.phase_int n

theorem indexed_eq_iff {m n : ℤ} (hm : Odd m) (hn : Odd n) :
    indexed m hm = indexed n hn ↔ m ≡ n [ZMOD 16] :=
  Subtype.ext_iff.trans (phase_eq_iff m n)

/-- The numerical indicator in the solution of the hexagons is precisely
the sign of the tensor categorification obtained by forgetting braiding. -/
theorem indexed_sign (n : ℤ) (odd : Odd n) :
    (indexed n odd).marking.sign = if Even ((n ^ 2 - 1) / 8) then 1 else -1 := by
  have h := triple_mem odd
  unfold triple at h
  have t := (div_eq_iff Sixteen.ofReal_sqrt_two_ne_zero).mp (phase_data h).2.2
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  rw [Charge.sign, MinimalExtension.isingSign, mul_comm, show (indexed n odd : ℂ) = phase n from rfl,
    ← t, neg_one_zpow_eq_ite]
  split <;> simp

/-- A canonical enumeration by the residues `1,3,…,15`. -/
def chargeAt (i : Fin 8) : Charge := indexed (2 * i.val + 1) ⟨i.val,rfl⟩

theorem chargeAt_injective : Function.Injective chargeAt := by
  intro i j h
  have e := (indexed_eq_iff _ _).mp h
  change (2 * (i.val : ℤ) + 1) % 16 = (2 * (j.val : ℤ) + 1) % 16 at e
  ext
  omega

/-- All eight positive charges occur exactly once. -/
def chargeEquiv : Fin 8 ≃ Charge := by
  let := Nat.finite_of_card_ne_zero (show Nat.card Charge ≠ 0 by rw [Charge.card]; decide)
  let := Fintype.ofFinite Charge
  refine Equiv.ofBijective chargeAt ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨chargeAt_injective, ?_⟩)
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Charge.card]

/-- The tensor row of the eight charged representatives. -/
theorem chargeAt_sign (i : Fin 8) :
    (chargeAt i).marking.sign = ![1,-1,-1,1,1,-1,-1,1] i := by
  unfold chargeAt
  rw [indexed_sign]
  revert i
  decide +kernel

/-- Four of the eight braid parameters are available on each tensor category. -/
theorem card_sign_fiber (ε : ℤˣ) : Nat.card {z : Charge // z.marking.sign = ε} = 4 := by
  let p := fun i : Fin 8 => (![1,-1,-1,1,1,-1,-1,1] : Fin 8 → ℤˣ) i = ε
  let e := chargeEquiv.subtypeEquiv (p := p) (q := fun z => z.marking.sign = ε)
    fun i => (congrArg (· = ε) (chargeAt_sign i)).symm.to_iff
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  unfold p
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide +kernel

end CatLib.Ising
