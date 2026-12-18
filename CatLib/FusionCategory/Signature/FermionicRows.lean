/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:17:50 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Verlinde

/-! # Galois action on the characters modulo a transparent fermion -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Sector
open CategoryTheory MonoidalCategory Matrix FusionCenter
open scoped Classical ComplexConjugate
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {r : RibbonStructure C}
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "D" => ∑ a : L, d a ^ 2
variable (B : Sector r)
set_option backward.isDefEq.respectTransparency false

theorem eigen (a i : L) (j : B.Label) :
    S a i / d a * S a j.val = ∑ l : B.Label, (B.coeff i j.val l.val : ℂ) * S a l.val := by
  apply mul_right_cancel₀ (ribbonSimpleDimension_ne_zero r a)
  rw [mul_right_comm,div_mul_cancel₀ _ (ribbonSimpleDimension_ne_zero r a),
    sMatrix_product_over,B.pairs,Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [B.right,coeff,Nat.cast_add,add_mul,add_mul]

/-- An automorphism takes a character to a unique row of the reduced matrix.
The input and the argument of the character may be arbitrary lifts. -/
theorem galois_row (σ : ℂ ≃+* ℂ) (a : L) :
    ∃ b : B.Label, ∀ i, σ (S a i / d a) = S b.val i / d b.val := by
  let v : B.Label → ℂ := fun j => σ (S a j.val)
  let w := v ᵥ* B.reduced⁻¹
  have recover : w ᵥ* B.reduced = v := by
    rw [show w = _ from (rfl : w = v ᵥ* B.reduced⁻¹),vecMul_vecMul,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp B.invertible),vecMul_one]
  obtain ⟨b,hb⟩ : ∃ b, w b ≠ 0 := by
    by_contra! zero
    rw [show w = 0 from funext zero, zero_vecMul] at recover
    obtain ⟨⟨j,t⟩,e⟩ := B.labels.surjective u
    have nz : σ (S a u) ≠ 0 := by
      rw [sMatrix_swap,sMatrix_vacuum_over]
      exact (map_ne_zero σ).mpr (ribbonSimpleDimension_ne_zero r a)
    apply nz
    have h : σ (S a j.val) = 0 := congrFun recover.symm j
    rw [← e]
    cases t
    · exact h
    · change σ (S a (B.flip j.val)) = 0
      rw [B.right,h]
  refine ⟨b,fun i => ?_⟩
  let A : Matrix B.Label B.Label ℂ := Matrix.of fun l j => B.coeff i j.val l.val
  let f (l : B.Label) := S l.val i / d l.val
  have eq : diagonal f * B.reduced = B.reduced * A := by
    ext l j
    rw [diagonal_mul,Matrix.mul_apply]
    exact (B.eigen l.val i j).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have eig : v ᵥ* A = σ (S a i / d a) • v := by
    funext j
    have h := congrArg σ (B.eigen a i j)
    rw [map_mul,map_sum] at h
    exact (Finset.sum_congr rfl fun l _ => by
      rw [map_mul,map_natCast,mul_comm]; rfl).trans h.symm
  have h : w ᵥ* diagonal f = σ (S a i / d a) • w := by
    apply Matrix.vecMul_injective_iff_isUnit.mpr B.invertible
    dsimp only
    rw [vecMul_vecMul,eq,← vecMul_vecMul,recover,eig,smul_vecMul,recover]
  have e := congrFun h b
  rw [vecMul_diagonal] at e
  apply mul_left_cancel₀ hb
  exact (mul_comm _ _).trans e.symm

theorem signed_row (σ : ℂ ≃+* ℂ) {δ : ℂ} (sq : δ ^ 2 = D) (a : L) :
    ∃ b : B.Label, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ i, σ (S a i / δ) = ε * (S b.val i / δ) := by
  have nz : δ ≠ 0 := by
    intro e
    have p := B.scale_sq
    rw [← sq,e] at p
    exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (pow_ne_zero 2 B.scale_ne)) (by simpa using p.symm)
  obtain ⟨b,hb⟩ := B.galois_row σ a
  let ε := σ (d a / δ) / (d b.val / δ)
  have scaled (i : L) : σ (S a i / δ) = ε * (S b.val i / δ) := by
    rw [show S a i / δ = S a i / d a * (d a / δ) by
      field_simp [ribbonSimpleDimension_ne_zero],map_mul,hb]
    unfold ε
    field_simp [ribbonSimpleDimension_ne_zero]
  have orth (l : L) : ∑ i : L, S l i / δ * (S l (fusionDualClass ℂ i) / δ) = 1 := by
    simp_rw [div_mul_div_comm,sMatrix_dual_right,← Finset.sum_div,← pow_two]
    rw [B.orthogonal,ite_eq_right (B.free _),ite_eq_left rfl,add_zero,← sq,div_self (pow_ne_zero _ nz)]
  refine ⟨b,ε,sq_eq_one_iff.mp ?_,scaled⟩
  calc
    ε ^ 2 = ε^2 * ∑ i : L, S b.val i / δ * (S b.val (fusionDualClass ℂ i) / δ) := by
      rw [orth,mul_one]
    _ = σ (∑ i : L, S a i / δ * (S a (fusionDualClass ℂ i) / δ)) := by
      rw [Finset.mul_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,scaled,scaled]
      ring
    _ = 1 := by rw [orth,map_one]

end CatLib.Fermionic.Sector
