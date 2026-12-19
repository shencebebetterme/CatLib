/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:33:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFourDeletion

/-! # Sharpness of the simultaneous tests on an isolated packet -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest.FourReflections
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "V" => Fin 4 → ℂ

variable {S : Finset ℕ} {p q : S}

/-- A matrix example only. No extension to the full ordered group is asserted. -/
theorem sharpness (size : (active p q).card = 4) :
    ∃ M : S → End ℂ (Fin 4 → ℂ),
      (∀ i : S, M i ^ 3 = 1) ∧
      (∀ X : Submodule ℂ (Fin 4 → ℂ), (∀ i ∈ active p q, ∀ x ∈ X, M i x ∈ X) →
        X ≠ ⊥ → X = ⊤) ∧
      total p q M = ⊤ ∧ testValues M (active p q) = ⊥ ∧
      loss M p q = 1 ∧ adjustmentCount M p q = 0 ∧
      (∀ i ∈ active p q, freedom M p q i = 1) ∧
      PairedBounds M p q 1 ∧ FirstBounds M p q 1 := by
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe (active p q)).trans size)
  let a : S → Fin 4 := fun i => if h : i ∈ active p q then e ⟨i,h⟩ else 0
  have inj : Set.InjOn a ↑(active p q) := by
    intro i hi j hj eq
    simp only [a,dite_eq_left (show i ∈ active p q from hi),dite_eq_left (show j ∈ active p q from hj)] at eq
    exact congrArg Subtype.val (e.injective eq)
  have onto (k : Fin 4) : ∃ j ∈ active p q, a j = k :=
    ⟨(e.symm k).val,(e.symm k).property,by
      simp only [a,dite_eq_left (e.symm k).property,Subtype.coe_eta,Equiv.apply_symm_apply]⟩
  let M := motion ∘ a
  have top : total p q M = ⊤ := full_span onto
  have zero : testValues M (active p q) = ⊥ := no_common onto
  have one : 1 ≤ loss M p q := by
    unfold loss
    rw [zero,finrank_bot,Nat.sub_zero]
    apply Submodule.one_le_finrank_iff.mpr
    intro h
    have mem := deletion inj
    change _ ∈ deletedValues p q M at mem
    rw [h] at mem
    exact constant_ne mem
  have sz : 3 ≤ (active p q).card := by omega
  have four : finrank ℂ (Fin 4 → ℂ) = 4 := by simp
  have h := adjusted_bound M sz top
  dsimp only at h
  rw [size,four] at h
  have exactK (i) (hi : i ∈ active p q) : freedom M p q i = 1 := by
    have lo := loss_le_freedom M hi
    have up := paired_adjusted M sz top hi
    dsimp only at up
    rw [size,four] at up
    omega
  refine ⟨M,fun i => motion_cube (a i),?_,top,zero,by omega,by omega,exactK,
    paired_bounds M sz top (fun i hi => (exactK i hi).ge),first_bounds M sz top one⟩
  intro X stable
  apply irreducible
  intro i
  obtain ⟨j,hj,rfl⟩ := onto i
  exact stable j hj

end CatLib.Frobenius.External.Chord.PacketTest.FourReflections
