/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:31:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FreeOpen
public import CatLib.FusionCategory.Frobenius.OrbitEtale
public import Mathlib.RingTheory.RingHom.Etale

/-! # Finite étaleness of the algebraic lift -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {G R : Type} [Group G] [CommRing R] {ρ : G →* RingAut R}
    {S D T : Subring R}

variable {m : ℕ}

theorem unit_tame {K B : Type} [Field K] [CommRing B] [IsLocalRing B]
    {p : ℕ} [Fact p.Prime] [CharP K p] (nu : ¬ IsUnit (p:B)) (h : (m:K) ≠ 0) :
    IsUnit (m:B) := by
  have cp : CharP (IsLocalRing.ResidueField B) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast (IsLocalRing.residue B),IsLocalRing.residue_eq_zero_iff]; exact nu)
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit,map_natCast]
  exact fun hm => h ((CharP.cast_eq_zero_iff K p m).mpr
    ((CharP.cast_eq_zero_iff _ p m).mp hm))

theorem FreeOn.free {a : Stable ρ S} (h : FreeOn a m) (u : IsUnit (m:S)) :
    FreeAction.Free a.action.range S := by
  rintro L _ ψ ⟨_,g,rfl⟩ fix
  have t : (m:L) ≠ 0 := by simpa only [map_natCast] using (u.map ψ).ne_zero
  exact Subtype.ext (h L t ψ g fix)

theorem OpenLift.le (h : OpenLift m ρ D S) : D ≤ S := h.fixed ▸ inf_le_left

theorem OpenLift.etale (h : OpenLift m ρ D S) (u : IsUnit (m:S)) :
    (Subring.inclusion h.le).Finite ∧ (Subring.inclusion h.le).Etale := by
  let _ := (Subring.inclusion h.le).toAlgebra
  have faithful : FaithfulSMul D S :=
    (faithfulSMul_iff_algebraMap_injective D S).mpr fun _ _ t =>
      Subtype.ext (congrArg (fun x : S => x.val) t)
  have gal := h.stable.galois h.le h.fixed
  let _ := @Fintype.ofFinite _ h.finite
  exact FreeAction.etale (A := D) (h.free.free u)

end CatLib.Frobenius.External.Companion.Specialization
