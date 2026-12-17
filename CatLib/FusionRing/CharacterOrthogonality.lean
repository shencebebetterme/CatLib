/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.BasedRingTrace

/-! # Orthogonality of distinct characters of a based ring -/

@[expose] public section
namespace CatLib.BasedRingData

variable {ι A k : Type*} [Ring A] [Fintype ι] [Field k] (B : BasedRingData ι A)

/-- Expanding a product in the distinguished basis computes its character. -/
theorem character_mul_basis (χ : A →+* k) (i j : ι) :
    χ (B.basis i) * χ (B.basis j) = ∑ l, (B.coeff i j l : k) * χ (B.basis l) := by
  rw [← map_mul, ← B.sum_coeff_smul]
  simp [zsmul_eq_mul]

/-- EGNO 8.14.1. The sum pairing one character on the basis with a distinct
character on the dual basis vanishes, also for multifusion rings. -/
theorem character_orthogonality (χ ψ : A →+* k) (hne : χ ≠ ψ) :
    ∑ i, χ (B.basis i) * ψ (B.basis (B.dual i)) = 0 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, χ (B.basis m) ≠ ψ (B.basis m) := by
    by_contra! h
    apply hne
    have eq : χ.toIntLinearMap = ψ.toIntLinearMap := B.basis.ext h
    exact RingHom.ext fun x => DFunLike.congr_fun eq x
  let s := ∑ i, χ (B.basis i) * ψ (B.basis (B.dual i))
  have h : χ (B.basis m) * s = s * ψ (B.basis m) := by
    dsimp only [s]
    rw [Finset.mul_sum, Finset.sum_mul]
    calc
      _ = ∑ i, ∑ j, (B.coeff m i j : k) * χ (B.basis j) * ψ (B.basis (B.dual i)) := by
        simp_rw [← mul_assoc, B.character_mul_basis χ m, Finset.sum_mul]
      _ = ∑ j, ∑ i, χ (B.basis j) * ((B.coeff (B.dual j) m (B.dual i) : k) * ψ (B.basis (B.dual i))) := by
        rw [Finset.sum_comm]
        simp_rw [← B.coeff_rotate m]
        ring_nf
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum, mul_assoc, B.character_mul_basis ψ]
        exact congrArg (_ * ·) (Equiv.sum_comp B.dual (fun l => (B.coeff (B.dual j) m l : k) * ψ (B.basis l)))
  have zero : (χ (B.basis m) - ψ (B.basis m)) * s = 0 := by linear_combination h
  exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hm)

end CatLib.BasedRingData
