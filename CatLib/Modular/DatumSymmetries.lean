/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:48:53 +08:00
-/
module

public import CatLib.Modular.Verlinde
public import CatLib.Modular.DatumCharacteristic
public import CatLib.FusionRing.CoordinateEquivalence

/-! # Permutations of an abstract modular datum

A permutation preserving the vacuum and the two matrices acts on the
integral row ring. The vacuum row forces characteristic zero, so the
inverse Verlinde formula identifies the integer coefficients exactly.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
set_option backward.isDefEq.respectTransparency false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] (D : ModularDatum k I)

/-- Permutations preserving the vacuum and both matrices. -/
def symmetries : Subgroup (Equiv.Perm I) where
  carrier := {σ | σ D.vacuum = D.vacuum ∧
    (∀ i j, D.S (σ i) (σ j) = D.S i j) ∧ ∀ i, D.T (σ i) = D.T i}
  one_mem' := ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro σ δ ⟨hσ, sσ, tσ⟩ ⟨hδ, sδ, tδ⟩
    exact ⟨(congrArg σ hδ).trans hσ, fun i j => (sσ _ _).trans (sδ i j),
      fun i => (tσ _).trans (tδ i)⟩
  inv_mem' := by
    rintro σ ⟨h, s, t⟩
    refine ⟨σ.symm_apply_eq.mpr h.symm, fun i j => ?_, fun i => ?_⟩
    · change D.S (σ.symm i) (σ.symm j) = D.S i j
      simpa only [Equiv.apply_symm_apply] using (s (σ.symm i) (σ.symm j)).symm
    · change D.T (σ.symm i) = D.T i
      simpa only [Equiv.apply_symm_apply] using (t (σ.symm i)).symm

/-- A unit-preserving match of two S-matrices identifies their structure
constants after mapping the integers into the ground field. -/
theorem coeff_cast_of_entries {J : Type*} [Fintype J] [DecidableEq J] (E : ModularDatum k J)
    (e : I ≃ J) (hu : e D.vacuum = E.vacuum) (hs : ∀ i j, E.S (e i) (e j) = D.S i j)
    (i j l : I) :
    (E.based.coeff (e i) (e j) (e l) : k) = (D.based.coeff i j l : k) := by
  have inv : E.S⁻¹.submatrix e e = D.S⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv, show E.S.submatrix e e = D.S from Matrix.ext hs]
  rw [E.verlinde_inverse, D.verlinde_inverse, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hu, hs, hs, hs, show E.S⁻¹ (e a) (e l) = D.S⁻¹ a l from
    congrArg (fun m : Matrix I I k => m a l) inv]

/-- The integer structure constants are determined by the vacuum and S alone. -/
theorem coeff_of_entries {J : Type*} [Fintype J] [DecidableEq J] (E : ModularDatum k J)
    (e : I ≃ J) (hu : e D.vacuum = E.vacuum) (hs : ∀ i j, E.S (e i) (e j) = D.S i j)
    (i j l : I) :
    E.based.coeff (e i) (e j) (e l) = D.based.coeff i j l := by
  let := D.charZero
  exact Int.cast_injective (α := k) (D.coeff_cast_of_entries E e hu hs i j l)

/-- Every matrix symmetry preserves the full integral multiplication table. -/
theorem symmetry_coeff (σ : D.symmetries) (i j l : I) :
    D.based.coeff (σ.val i) (σ.val j) (σ.val l) = D.based.coeff i j l :=
  D.coeff_of_entries D σ.val σ.property.1 σ.property.2.1 i j l

/-- The induced action on the row ring. -/
def symmetryOnRows (σ : D.symmetries) : D.rowRing ≃+* D.rowRing :=
  D.based.ringEquivOfCoefficients D.based σ.val
    (fun i j l => (D.symmetry_coeff σ i j l).symm)

@[simp] theorem symmetryOnRows_basis (σ : D.symmetries) (i : I) :
    D.symmetryOnRows σ (D.based.basis i) = D.based.basis (σ.val i) :=
  D.based.ringEquivOfCoefficients_basis D.based σ.val _ i

end CatLib.ModularDatum
