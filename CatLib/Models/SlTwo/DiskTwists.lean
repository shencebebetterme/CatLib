/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.ProjectiveOrder
public import CatLib.LinearAlgebra.ScalarPower
public import CatLib.RepresentationTheory.Projective.InvariantBlock

/-! # Two disk twists with infinite projective image
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.DiskTwists
open Matrix

/-- Full twist on the separating disk. -/
def neck (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![a ^ 8, 0; a ^ 6 - a ^ 2, 1]

/-- Full twist of two strands on the second disk. -/
def bridge (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, a ^ 6 - a ^ 2; 0, a ^ 8]

/-- Quotient of the full twist of three strands. -/
def triple (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-a ^ 3, a ^ 5 - a ^ 13; 0, -a ^ 15]

theorem nonzero {r : ℕ} {a : ℂ} (hζ : IsPrimitiveRoot (a ^ 4) r) (hr : 0 < r) : a ≠ 0 :=
  fun h => hζ.ne_zero hr.ne' (by simp [h])

theorem bridge_mul_inv {a : ℂ} (ha : a ≠ 0) :
    bridge a * bridge a⁻¹ = 1 := by
  unfold bridge
  have h1 : 1 * (a⁻¹ ^ 6 - a⁻¹ ^ 2) + (a ^ 6 - a ^ 2) * a⁻¹ ^ 8 = 0 := by
    field_simp
    ring
  have h2 : a ^ 8 * a⁻¹ ^ 8 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
  rw [Matrix.mul_fin_two, Matrix.one_fin_two, h1, h2]
  simp

theorem triple_mul_inv {a : ℂ} (ha : a ≠ 0) :
    triple a * triple a⁻¹ = 1 := by
  unfold triple
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  ring

theorem neck_bridge_det {a : ℂ} (ha : a ≠ 0) :
    (neck a * bridge a⁻¹).det = 1 := by
  unfold neck bridge
  rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  field_simp
  ring

theorem neck_bridge_trace {a : ℂ} (ha : a ≠ 0) :
    (neck a * bridge a⁻¹).trace = (a ^ 4 + (a ^ 4)⁻¹) ^ 2 - (a ^ 4 + (a ^ 4)⁻¹) := by
  unfold neck bridge
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  field_simp
  ring

theorem neck_triple_trace_sq {a : ℂ} (ha : a ≠ 0) :
    (neck a * triple a⁻¹).trace ^ 2 =
      (neck a * triple a⁻¹).det *
        ((a ^ 4 + (a ^ 4)⁻¹ + 2) * (a ^ 4 + (a ^ 4)⁻¹ - 1) ^ 4) := by
  unfold neck triple
  rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
  field_simp
  ring

/-- Masbaum's word on the two-dimensional block. -/
theorem neck_bridge_pow_ne {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10)
    {a : ℂ} (hζ : IsPrimitiveRoot (a ^ 4) r) (m : ℕ) (hm : 0 < m) (s : ℂ) :
    (neck a * bridge a⁻¹) ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have ha := nonzero hζ (by omega)
  exact pow_ne_smul_one_of_trace_eq h5 h6 h10 hζ _ (neck_bridge_det ha) (neck_bridge_trace ha) hm s

/-- At level eight the two-strand word is replaced by a three-strand twist. -/
theorem neck_triple_pow_ne {a : ℂ} (hζ : IsPrimitiveRoot (a ^ 4) 10)
    (m : ℕ) (hm : 0 < m) (s : ℂ) :
    (neck a * triple a⁻¹) ^ m ≠ s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have ha := nonzero hζ (by decide)
  refine pow_ne_smul_one_of_trace_sq_eq_ten hζ _ ?_ (neck_triple_trace_sq ha) hm s
  rw [Matrix.det_mul]
  simp [neck, triple, Matrix.det_fin_two_of, ha]

section
variable {G : Type*} [Group G] {ψ : G → G → ℂˣ} {X : ProjectiveRep ψ}
    {L : (Fin 2 → ℂ) →ₗ[ℂ] X.V} {g h : G} {a : ℂ}

/-- The two twist formulas need only hold on a quotient of an invariant block.
Both choices of orientation of the second twist are allowed. -/
theorem infinite_image_of_quotient_twists {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : (ι → ℂ) →ₗ[ℂ] X.V} (inj : Function.Injective L)
    {M N : Matrix ι ι ℂ} (hg : X.OnBlock L g M) (hh : X.OnBlock L h N)
    {P : Matrix (Fin 2) ι ℂ} {Q : Matrix ι (Fin 2) ℂ} (split : P * Q = 1)
    (hm : P * M = neck a * P) (B : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hn : P * N = B a * P ∨ P * N = B a⁻¹ * P) (hinv : B a * B a⁻¹ = 1)
    (hinf : ∀ m : ℕ, 0 < m → ∀ s : ℂ, (neck a * B a⁻¹) ^ m ≠ s • 1) :
    (Set.range (X.conjugation X)).Infinite := by
  obtain ⟨t, A, ht, ha⟩ : ∃ t : G, ∃ A : Matrix ι ι ℂ,
      X.OnBlock L t A ∧ P * A = B a⁻¹ * P := by
    rcases hn with hn | hn
    · have hu := (Matrix.isUnit_iff_isUnit_det N).mp (hh.isUnit inj)
      exact ⟨h⁻¹, N⁻¹, hh.inv inj, Matrix.intertwine_right_inv hn
        (Matrix.mul_nonsing_inv _ hu) (mul_eq_one_comm.mp hinv)⟩
    · exact ⟨h, N, hh, hn⟩
  refine (hg.mul ht).infinite_image inj fun m hpos c eq => hinf m hpos c ?_
  apply Matrix.scalar_pow_quotient split _ eq
  rw [← Matrix.mul_assoc, hm, Matrix.mul_assoc, ha, Matrix.mul_assoc]

theorem infinite_image_of_twists (inj : Function.Injective L)
    (hg : X.OnBlock L g (neck a)) (B : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hh : X.OnBlock L h (B a) ∨ X.OnBlock L h (B a⁻¹)) (hinv : B a * B a⁻¹ = 1)
    (hinf : ∀ m : ℕ, 0 < m → ∀ s : ℂ, (neck a * B a⁻¹) ^ m ≠ s • 1) :
    (Set.range (X.conjugation X)).Infinite := by
  rcases hh with hh|hh <;>
    exact infinite_image_of_quotient_twists inj hg hh (one_mul (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (by simp) B (by simp) hinv hinf

theorem infinite_image_bridge {r : ℕ} (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10)
    (hζ : IsPrimitiveRoot (a ^ 4) r) (inj : Function.Injective L)
    (hg : X.OnBlock L g (neck a)) (hh : X.OnBlock L h (bridge a) ∨ X.OnBlock L h (bridge a⁻¹)) :
    (Set.range (X.conjugation X)).Infinite :=
  infinite_image_of_twists inj hg bridge hh (bridge_mul_inv (nonzero hζ (by omega)))
    (neck_bridge_pow_ne h5 h6 h10 hζ)

theorem infinite_image_triple (hζ : IsPrimitiveRoot (a ^ 4) 10) (inj : Function.Injective L)
    (hg : X.OnBlock L g (neck a)) (hh : X.OnBlock L h (triple a) ∨ X.OnBlock L h (triple a⁻¹)) :
    (Set.range (X.conjugation X)).Infinite :=
  infinite_image_of_twists inj hg triple hh (triple_mul_inv (nonzero hζ (by decide)))
    (neck_triple_pow_ne hζ)

end

end CatLib.SlTwo.DiskTwists
