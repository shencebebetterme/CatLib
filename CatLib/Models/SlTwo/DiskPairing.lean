/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Models.SlTwo.DiskTwists

/-! # Nondegenerate pairings and the disk twist criterion
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.DiskTwists
open Matrix

/-- Pairings of two disk states with the empty closure and a meridian. -/
def gram (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let d := -a ^ 2 - a⁻¹ ^ 2
  let t := -a ^ 4 - a⁻¹ ^ 4
  !![d, d ^ 2; d ^ 2, d * t ^ 2]

/-- Pairings of the three disk states used at level eight. -/
def gramThree (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let d := -a ^ 2 - a⁻¹ ^ 2
  let t := -a ^ 4 - a⁻¹ ^ 4
  !![d ^ 2, d ^ 3, d; d ^ 2 * t, d * t ^ 3, d * t; d * t ^ 2, d ^ 2 * t ^ 2, d ^ 2]

variable {a : ℂ} {r : ℕ}

private theorem factors_ne_zero (hr : 5 ≤ r) (hζ : IsPrimitiveRoot (a ^ 4) r) :
    -a ^ 2 - a⁻¹ ^ 2 ≠ 0 ∧ -a ^ 4 - a⁻¹ ^ 4 ≠ 0 ∧
      (-a ^ 4 - a⁻¹ ^ 4) ^ 2 - (-a ^ 2 - a⁻¹ ^ 2) ^ 2 ≠ 0 := by
  have ha := nonzero hζ (by omega)
  have hne (k : ℕ) (hk : 0 < k) (hl : k < r) : (a ^ 4) ^ k ≠ 1 := fun h =>
    hl.not_ge (Nat.le_of_dvd hk (hζ.dvd_of_pow_eq_one k h))
  have eq : (-a ^ 4 - a⁻¹ ^ 4) ^ 2 - (-a ^ 2 - a⁻¹ ^ 2) ^ 2 =
      (a ^ 4 - 1) * ((a ^ 4) ^ 3 - 1) / a ^ 8 := by field_simp; ring
  rw [eq]
  refine ⟨?_, ?_, div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ?_)
    (sub_ne_zero.mpr (hne 3 (by decide) (by omega)))) (pow_ne_zero _ ha)⟩
  · intro h
    field_simp at h
    apply hne 2 (by decide) (by omega)
    linear_combination (1 - a ^ 4) * h
  · intro h
    field_simp at h
    apply hne 4 (by decide) (by omega)
    linear_combination (1 - a ^ 8) * h
  · simpa using hne 1 (by decide) (by omega)

theorem det_gram_ne_zero (hr : 5 ≤ r) (hζ : IsPrimitiveRoot (a ^ 4) r) :
    (gram a).det ≠ 0 := by
  obtain ⟨hd,_,he⟩ := factors_ne_zero hr hζ
  dsimp [gram]
  rw [Matrix.det_fin_two_of]
  convert mul_ne_zero (pow_ne_zero 2 hd) he using 1
  ring

theorem det_gramThree_ne_zero (hr : 5 ≤ r) (hζ : IsPrimitiveRoot (a ^ 4) r) :
    (gramThree a).det ≠ 0 := by
  obtain ⟨hd,ht,he⟩ := factors_ne_zero hr hζ
  dsimp [gramThree]
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one]
  convert neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hd) ht) (pow_ne_zero 2 he)) using 1
  ring

/-- The separating twist on three states. -/
def neckThree (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a ^ 8, 0, 0; a ^ 6 - a ^ 2, 1, 0; 0, 0, 1]

/-- The three-strand twist. The undetermined coefficient drops out in the quotient. -/
def tripleThree (a s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-a ^ 3, a ^ 5 - a ^ 13, 0; 0, -a ^ 15, 0; 0, s, -a ^ 3]

variable {G : Type*} [Group G] {ψ : G → G → ℂˣ} {X : ProjectiveRep ψ} {g h : G}

theorem infinite_image_of_two_pairings (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10)
    (hζ : IsPrimitiveRoot (a ^ 4) r)
    {L : (Fin 2 → ℂ) →ₗ[ℂ] X.V} {F : X.V → (Fin 2 → ℂ)}
    (he : ∀ x, F (L x) = gram a *ᵥ x)
    (hg : X.OnBlock L g (neck a) ∨ X.OnBlock L g (neck a⁻¹))
    (hh : X.OnBlock L h (bridge a) ∨ X.OnBlock L h (bridge a⁻¹)) :
    (Set.range (X.conjugation X)).Infinite := by
  have inj := Matrix.injective_of_mulVec_eq (det_gram_ne_zero h5 hζ) he
  rcases hg with hg|hg
  · exact infinite_image_bridge h5 h6 h10 hζ inj hg hh
  · apply infinite_image_bridge (h := h) h5 h6 h10 _ inj hg
    · rwa [inv_inv, or_comm]
    · rw [inv_pow]
      exact hζ.inv

theorem infinite_image_of_three_pairings (hζ : IsPrimitiveRoot (a ^ 4) 10)
    {L : (Fin 3 → ℂ) →ₗ[ℂ] X.V} {F : X.V → (Fin 3 → ℂ)}
    (he : ∀ x, F (L x) = gramThree a *ᵥ x)
    (hg : X.OnBlock L g (neckThree a) ∨ X.OnBlock L g (neckThree a⁻¹))
    (hh : ∃ s, X.OnBlock L h (tripleThree a s) ∨ X.OnBlock L h (tripleThree a⁻¹ s)) :
    (Set.range (X.conjugation X)).Infinite := by
  have inj := Matrix.injective_of_mulVec_eq (det_gramThree_ne_zero (by decide) hζ) he
  let P : Matrix (Fin 2) (Fin 3) ℂ := !![1,0,0; 0,1,0]
  have split : P * Pᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have hm (b : ℂ) : P * neckThree b = neck b * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, neckThree, neck, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  obtain ⟨s,hh⟩ := hh
  have hn (b : ℂ) : P * tripleThree b s = triple b * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, tripleThree, triple, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have aux {b : ℂ} (hb : IsPrimitiveRoot (b ^ 4) 10) (hg : X.OnBlock L g (neckThree b))
      (hu : X.OnBlock L h (tripleThree b s) ∨ X.OnBlock L h (tripleThree b⁻¹ s)) :
      (Set.range (X.conjugation X)).Infinite := by
    rcases hu with hu | hu <;>
      exact infinite_image_of_quotient_twists inj hg hu split (hm _) triple (by simp [hn])
        (triple_mul_inv (nonzero hb (by decide))) (neck_triple_pow_ne hb)
  rcases hg with hg|hg
  · exact aux hζ hg hh
  · exact aux (by rw [inv_pow]; exact hζ.inv) hg (by rwa [inv_inv, or_comm])

end CatLib.SlTwo.DiskTwists
