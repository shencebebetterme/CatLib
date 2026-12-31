/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:17:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PrimeCurves
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.AdicCompletion.Noetherian

/-! # The p-adic coefficient map on complete local rings
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

variable {ℓ : ℕ} [Fact ℓ.Prime]

omit [IsNoetherianRing R] [Fact ℓ.Prime] in
theorem residue_ell [CharP (ResidueField R) ℓ] :
    (ℓ : R) ∈ maximalIdeal R := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast]
  exact CharP.cast_eq_zero (ResidueField R) _

variable (R ℓ) [CharP (ResidueField R) ℓ]

def digits (n : ℕ) : ZMod (ℓ ^ n) →+* R ⧸ maximalIdeal R ^ n :=
  ZMod.castHom (ringChar.dvd (by
    rw [Nat.cast_pow,← map_natCast (Ideal.Quotient.mk _),← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (residue_ell (ℓ := ℓ)) n))) _

def padic [IsAdicComplete (maximalIdeal R) R] : ℤ_[ℓ] →+* R :=
  IsAdicComplete.liftRingHom (maximalIdeal R)
    (fun n => (digits R ℓ n).comp (PadicInt.toZModPow n)) (by
      intro m n h
      rw [← PadicInt.zmod_cast_comp_toZModPow m n h,← RingHom.comp_assoc,← RingHom.comp_assoc]
      exact congrArg (fun g : ZMod (ℓ^n) →+* R ⧸ maximalIdeal R ^ m =>
        g.comp (PadicInt.toZModPow n)) (Subsingleton.elim _ _))


section
variable {S : Type*} [CommRing S] [IsLocalRing S] {R ℓ}

omit [IsNoetherianRing R] in
theorem finite_residue [Finite (ResidueField R)] (f : R →+* S) (h : Surjective f) :
    Finite (ResidueField S) := by
  have : IsLocalHom f := IsLocalHom.of_surjective _ h
  apply Finite.of_surjective (ResidueField.map f)
  intro z
  obtain ⟨s,rfl⟩ := residue_surjective z
  obtain ⟨r,rfl⟩ := h s
  exact ⟨residue R r,ResidueField.map_residue f _⟩

omit [IsNoetherianRing R] [Fact ℓ.Prime] in
theorem residue_quotient (f : R →+* S) (h : Surjective f) :
    CharP (ResidueField S) ℓ := by
  have : IsLocalHom f := IsLocalHom.of_surjective _ h
  refine ⟨fun i => ?_⟩
  rw [← map_natCast (ResidueField.map f),map_eq_zero_iff _ (RingHom.injective _),
    CharP.cast_eq_zero_iff (ResidueField R) ℓ]

end

end CatLib.Frobenius.Deformation
