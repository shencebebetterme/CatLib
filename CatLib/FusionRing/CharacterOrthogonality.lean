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

variable {ι A : Type*} [Ring A] [Fintype ι]

section
variable {k G : Type*} [Ring k] [Group G] (B : BasedRingData ι A)

/-- Expanding a product in the distinguished basis computes its character. -/
theorem character_mul_basis (χ : A →+* k) (i j : ι) :
    χ (B.basis i) * χ (B.basis j) = ∑ l, (B.coeff i j l : k) * χ (B.basis l) := by
  rw [← map_mul, ← B.sum_coeff_smul]
  simp [zsmul_eq_mul]

variable (γ : B.toPositiveBasis.Grading G) (d e : ι → k)
open scoped Classical

/-- Pair two functions on the basis over a single graded component,
applying duality in the second variable. -/
noncomputable def componentPairing (g : G) : k :=
  ∑ i, if γ.degree i = g then d i * e (B.dual i) else 0

/-- Translation of the pairing intertwines the two multiplication
actions. The values may lie in a noncommutative ring and may vanish. -/
theorem componentPairing_translate
    (prod : ∀ i j, ∑ l, (B.coeff i j l : k) * d l = d i * d j)
    (prod' : ∀ i j, ∑ l, (B.coeff i j l : k) * e l = e i * e j) (a : ι) (g : G) :
    d a * B.componentPairing γ d e g =
      B.componentPairing γ d e (γ.degree a * g) * e a := by
  have dual (j : ι) : ∑ b, (B.coeff a b j : k) * e (B.dual b) = e (B.dual j) * e a := by
    simp_rw [B.coeff_rotate a]
    rw [← prod']
    exact Equiv.sum_comp B.dual (fun b => (B.coeff (B.dual j) a b : k) * e b)
  calc
    _ = ∑ b, ∑ j, if γ.degree b = g then (B.coeff a b j : k) * d j * e (B.dual b)
        else 0 := by
      rw [componentPairing,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hg : γ.degree b = g
      · simp only [hg,ite_true]
        rw [← Finset.sum_mul,prod,mul_assoc]
      · simp [hg]
    _ = ∑ j, ∑ b, if γ.degree j = γ.degree a * g then
        d j * ((B.coeff a b j : k) * e (B.dual b)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases z : B.coeff a b j = 0
      · simp [z]
      · rw [γ.mul_degree a b j z, (Int.cast_commute (B.coeff a b j) (d j)).eq, mul_assoc]
        simp
    _ = _ := by
      rw [componentPairing,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hg : γ.degree j = γ.degree a * g
      · simp only [hg,ite_true]
        rw [← Finset.mul_sum,dual,mul_assoc]
      · simp [hg]

end

section

variable {G k : Type*} [Group G] [Field k] (B : BasedRingData ι A)
    (γ : B.toPositiveBasis.Grading G) (d : ι → k)

/-- The formal categorical dimension in a graded component for the character d. -/
noncomputable def componentCharacterWeight (g : G) : k := B.componentPairing γ d d g

/-- If d(a) is nonzero, translation by its degree preserves the sum of
d(i)d(i*) in each component. -/
theorem componentCharacterWeight_translate
    (prod : ∀ a b, ∑ j, (B.coeff a b j : k) * d j = d a * d b) (a : ι) (ha : d a ≠ 0)
    (g : G) :
    B.componentCharacterWeight γ d g = B.componentCharacterWeight γ d (γ.degree a * g) := by
  have h := B.componentPairing_translate γ d d prod prod a g
  rw [mul_comm _ (d a)] at h
  exact mul_left_cancel₀ ha h

end

variable {k : Type*} [Field k] (B : BasedRingData ι A)

/-- Distinct restrictions to the neutral component force orthogonality
on each component separately. -/
theorem component_character_orthogonality {G : Type*} [Group G]
    (γ : B.toPositiveBasis.Grading G) (χ ψ : A →+* k)
    (m : ι) (hm : γ.degree m = 1) (ne : χ (B.basis m) ≠ ψ (B.basis m)) (g : G) :
    B.componentPairing γ (fun i => χ (B.basis i)) (fun i => ψ (B.basis i)) g = 0 := by
  have h := B.componentPairing_translate γ (fun i => χ (B.basis i)) (fun i => ψ (B.basis i))
    (fun i j => (B.character_mul_basis χ i j).symm)
    (fun i j => (B.character_mul_basis ψ i j).symm) m g
  rw [hm,one_mul,mul_comm _ (ψ (B.basis m))] at h
  by_contra nz
  exact ne (mul_right_cancel₀ nz h)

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
  let γ : B.toPositiveBasis.Grading Unit := ⟨fun _ => 1,fun _ _ _ _ => rfl⟩
  simpa [componentPairing,γ] using B.component_character_orthogonality γ χ ψ m rfl hm 1

end CatLib.BasedRingData
