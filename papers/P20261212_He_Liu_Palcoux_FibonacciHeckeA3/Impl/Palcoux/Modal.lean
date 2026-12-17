/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Lambda
public import CatLib.NumberTheory.ComplexEmbeddings

/-! # Modular identities for the exceptional restriction matrix -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

/-- Identities of the actual spherical center. These include ordinary
integrality and Galois symmetry, and the low-degree rotation equations. -/
structure Modal (L : Type*) [Fintype L] extends Data L where
  t : L → ℂ
  uq : toData.q u = W 0 0
  nz : ∀ i, toData.q i ≠ 0
  finite : ∃ n : ℕ, 0 < n ∧ ∀ i, t i ^ n = 1
  fixed_t : ∀ i, toData.m i ≠ 0 → t i = 1
  braid : ∀ i j, ∑ k, S i k * (t k)⁻¹ * S k j = t i * S i j * t j
  integral : ∀ i j, IsIntegral ℤ (S i j / toData.q i)
  verlinde : ∀ i, ∃ n : ℕ, ∑ j, S i j * S i j * conj (S i j) / toData.q j = (n : ℂ)
  gal : ∀ σ : ℂ ≃+* ℂ, ∃ π : Equiv.Perm L, ∃ ε : L → ℂ,
    (∀ i, ε i = 1 ∨ ε i = -1) ∧
    (∀ i j, σ (S j i) = ε i * S j (π i)) ∧
    (∀ i, σ (σ (t i)) = t (π i))
  first : ∀ j, ∑ i, toData.q i * (r i j : ℂ) * t i = if j = 0 then 1 else 0
  second : ∀ j, ∑ i, toData.q i * (r i j : ℂ) * t i ^ 2 = ![1,1,1,0,0,1,1] j
  third : (∑ i, toData.q i * (r i 1 : ℂ) * t i ^ 3) ^ 3 = 1
  descent : ∀ m k : ℕ, 0 < m → 0 < k → k.Coprime 5 →
    (∀ a : ℕ, 0 < a → ∑ i, toData.q i * (toData.gamma i : ℂ) * t i ^ (m*k*a) = 0) →
    ∑ i, toData.q i * (toData.gamma i : ℂ) * t i ^ m = 0

namespace Modal
variable {L : Type*} [Fintype L] (d : Modal L)

theorem t_pick (j : Fin 4) : d.t (d.pick j) = 1 := by
  apply d.fixed_t
  rw [d.m_pick]
  exact (show ∀ i, weights i ≠ 0 by decide) j

theorem t_norm (i : L) : ‖d.t i‖ = 1 := by
  obtain ⟨n,hn,h⟩ := d.finite
  exact Complex.norm_eq_one_of_pow_eq_one (h i) hn.ne'

theorem t_conj (i : L) : conj (d.t i) = (d.t i)⁻¹ :=
  (Complex.inv_eq_conj (d.t_norm i)).symm

theorem q_eq (i : L) : 60 * d.q i = d.X i + d.Y i * (2 * (φ : ℂ) - 1) :=
  d.q_formula d.uq i

theorem q_real (i : L) : conj (d.q i) = d.q i := by
  have h := congrArg conj (d.q_eq i)
  rw [map_mul,map_ofNat,map_add,map_intCast,map_mul,map_intCast,map_sub,map_mul,map_ofNat,
    Complex.conj_ofReal,map_one,← d.q_eq] at h
  exact mul_left_cancel₀ (by norm_num : (60 : ℂ) ≠ 0) h

theorem reciprocal (i : L) : IsIntegral ℤ ((d.q i)⁻¹) := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  have eq : ((d.q i)⁻¹)^2 =
      ∑ j, conj (d.S i j / d.q i) * (d.S i j / d.q i) := by
    symm
    calc
      _ = (∑ j, conj (d.S j i) * d.S j i) / (d.q i)^2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_div₀,d.q_real,d.symm i j,div_mul_div_comm,sq]
      _ = _ := by rw [d.orth,ite_eq_left rfl,inv_pow,one_div]
  rw [eq]
  apply IsIntegral.sum
  intro j _
  exact ((d.integral i j).map (conj : ℂ →+* ℂ).toIntAlgHom).mul (d.integral i j)

theorem conjugate_phi : ∃ σ : ℂ ≃+* ℂ, σ (φ : ℂ) = 1 - (φ : ℂ) := by
  have alg : (φ : ℂ) ∈ algebraicClosure ℚ ℂ := by
    apply mem_algebraicClosure_iff'.mpr
    have sq : (2 * (φ : ℂ) - 1)^2 = 5 := by linear_combination 4 * phi_sq
    have h : IsIntegral ℚ (2 * (φ : ℂ) - 1) := IsIntegral.of_pow (by decide : 0 < 2)
      (by rw [sq]; exact_mod_cast (show IsIntegral ℚ ((5 : ℕ) : ℂ) from isIntegral_natCast _))
    have h' : IsIntegral ℚ ((2 * (φ : ℂ) - 1 + 1) * ((1/2 : ℚ) : ℂ)) :=
      (h.add isIntegral_one).mul (isIntegral_algebraMap (x := (1/2 : ℚ)))
    convert h' using 1
    push_cast
    ring
  have irr : ¬ ∃ q : ℚ, (q : ℂ) = (φ : ℂ) := by
    rintro ⟨q,e⟩
    exact Real.goldenRatio_irrational ⟨q,by exact_mod_cast e⟩
  obtain ⟨σ,h⟩ := exists_complex_aut_moving alg irr
  refine ⟨σ,?_⟩
  have eq := congrArg σ phi_sq
  rw [map_pow,map_add,map_one] at eq
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (σ (φ : ℂ) - (φ : ℂ)) * (σ (φ : ℂ) - (1 - (φ : ℂ))) = 0 by
    linear_combination eq - phi_sq)).resolve_left (sub_ne_zero.mpr h)

theorem norm_dvd (i : L) : d.X i ^ 2 - 5 * d.Y i ^ 2 ∣ (3600 : ℤ) := by
  obtain ⟨σ,h⟩ := conjugate_phi
  have e := congrArg σ (d.q_eq i)
  rw [map_mul,map_ofNat,map_add,map_intCast,map_mul,map_intCast,map_sub,map_mul,map_ofNat,h,
    map_one] at e
  have prod : ((d.X i ^ 2 - 5 * d.Y i ^ 2 : ℤ) : ℂ) = 3600 * (d.q i * σ (d.q i)) := by
    push_cast
    rw [show 3600 * (d.q i * σ (d.q i)) = (60 * d.q i) * (60 * σ (d.q i)) by ring,d.q_eq,e]
    linear_combination 4 * (d.Y i : ℂ)^2 * phi_sq
  have ne : d.X i ^ 2 - 5 * d.Y i ^ 2 ≠ 0 := by
    suffices ((d.X i ^ 2 - 5 * d.Y i ^ 2 : ℤ) : ℂ) ≠ 0 by exact_mod_cast this
    rw [prod]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (d.nz i) ((map_ne_zero σ).mpr (d.nz i)))
  apply dvd_of_integral_div ne
  rw [prod,Int.cast_ofNat,← div_div,div_self (by norm_num : (3600 : ℂ) ≠ 0),one_div,mul_inv]
  have hi := (d.reciprocal i).map σ.toRingHom.toIntAlgHom
  change IsIntegral ℤ (σ ((d.q i)⁻¹)) at hi
  rw [map_inv₀] at hi
  exact (d.reciprocal i).mul hi

end Modal
end Palcoux
end CatLib.MoritaClassification
