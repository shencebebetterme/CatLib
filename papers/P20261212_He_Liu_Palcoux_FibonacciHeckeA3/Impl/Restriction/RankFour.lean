/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Units
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.PivotSpectrum
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles
public import CatLib.FusionCategory.Dimension.GoldenRatio

/-! # The dual dimension list at module rank four

The vacuum vector gives a divisibility condition on the irrational part of
each dimension. Together with the Gram matrix of evaluation this yields three
second moments on eight nonnegative pairs (a,b). The nonnegative expression
(2a − 7b)² + 3b² − 4 sums to zero, leaving only (1,0), (3,1) and (4,1).
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction Actions Matrix
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
attribute [local instance] centerRigid fusionCategory_center

namespace RankFour

private def w (i : Fin 29) : ℤ :=
  (scaledSKey i 0).2 - (if i = 9 then 180 else 0) - (if i = 15 then 180 else 0)

private theorem relation (k : Fin 7) (hk : candidate 1 2 (twistOne k) ≠ 0) :
    (∑ j, (w j : ℝ) * scaledS j k) = 0 := by
  have cert : ∀ l, candidate 1 2 (twistOne l) ≠ 0 →
      (∑ j, w j * (scaledSKey j l).1) = 0 ∧
      (∑ j, w j * (scaledSKey j l).2) = 0 := by decide +kernel
  simp only [scaledS, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Int.cast_mul, ← Int.cast_sum, (cert k hk).1, (cert k hk).2]
  simp

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
local notation "Rib" => ribbonCenterOfSpherical ℂ h.p h.spherical
local notation "S" => sphericalS h.p h.spherical

private theorem coeff_relation (hm : h.m = candidate 1 2) (i : SimpleClass C) :
    ∑ j, (scaledSKey j 0).2 * (coeff (h.e j) i : ℤ) =
      180 * coeff (h.e 9) i + 180 * coeff (h.e 15) i := by
  let := SimpleClass.fintype ℂ C
  let := Fintype.ofEquiv (Fin 29) h.e
  have q : ∑ l, (w (h.e.symm l) : ℂ) * (coeff l i : ℂ) = 0 := by
    apply column_relation h.p h.spherical Rib (centerBraidingTwist_induced h.p)
    intro l hl
    obtain ⟨x,rfl⟩ := h.e.surjective l
    have ne : candidate 1 2 x ≠ 0 := hm ▸ (show h.m x ≠ 0 from hl)
    obtain ⟨k,rfl⟩ := (show ∀ x, candidate 1 2 x ≠ 0 → ∃ k, twistOne k = x by decide) x ne
    rw [← h.e.sum_comp]
    change ∑ j, (w (h.e.symm (h.e j)) : ℂ) * S (h.e j) (h.e (twistOne k)) = 0
    simp only [h.entry, Equiv.symm_apply_apply, ← mul_div_assoc, ← Finset.sum_div]
    rw [show (∑ j, (w j : ℂ) * (scaledS j k : ℂ)) = 0 by exact_mod_cast relation k ne]
    simp
  rw [← h.e.sum_comp] at q
  simp only [Equiv.symm_apply_apply] at q
  have q' : ∑ j, w j * (coeff (h.e j) i : ℤ) = 0 := by exact_mod_cast q
  simp [w,sub_mul,ite_mul,Finset.sum_sub_distrib] at q'
  linarith

theorem divisible (hm : h.m = candidate 1 2) (i : SimpleClass C) (a b : ℤ)
    (d : fusionFPDim ℂ i.rep = a + (2 * b : ℤ) * φ) : 3 ∣ b := by
  have v := h.restricted_dim i
  rw [d] at v
  let x := ∑ j, (scaledSKey j 0).1 * (coeff (h.e j) i : ℤ)
  let y := ∑ j, (scaledSKey j 0).2 * (coeff (h.e j) i : ℤ)
  have e : (x : ℝ) + y * φ = ((60*a : ℤ) : ℝ) + ((120*b : ℤ) : ℝ) * φ := by
    calc
      _ = ∑ j, scaledS j 0 * (coeff (h.e j) i : ℝ) := by
        simp only [x,y,scaledS,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [v]; push_cast; ring
  have t := (GoldenRatio.coeff e).2
  unfold y at t
  rw [coeff_relation h hm i] at t
  omega

private theorem excess (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : b = 0 → a ≠ 0) :
    0 ≤ 4 * (a*a) - 28 * (a*b) + 52 * (b*b) - 4 ∧
    (4 * (a*a) - 28 * (a*b) + 52 * (b*b) - 4 = 0 →
      (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1)) := by
  by_cases z : b = 0
  · subst b
    have : 1 ≤ a := by omega
    rcases eq_or_lt_of_le this with h|h
    · subst a; decide
    · have : 2 ≤ a := by omega
      constructor
      · nlinarith
      · intro t; exfalso; nlinarith
  by_cases u : b = 1
  · subst b
    by_cases h : a = 3
    · subst a; decide
    by_cases h' : a = 4
    · subst a; decide
    have : a ≤ 2 ∨ 5 ≤ a := by omega
    rcases this with l|l <;> constructor
    · nlinarith
    · intro t; exfalso; nlinarith
    · nlinarith
    · intro t; exfalso; nlinarith
  have : 2 ≤ b := by omega
  constructor
  · nlinarith [sq_nonneg (2*a-7*b)]
  · intro t; exfalso; nlinarith [sq_nonneg (2*a-7*b)]

private theorem histogram {J : Type*} [Fintype J] (n : Fintype.card J = 8)
    (a b : J → ℤ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hn : ∀ i, b i = 0 → a i ≠ 0)
    (aa : a ⬝ᵥ a = 84) (ab : a ⬝ᵥ b = 22) (bb : b ⬝ᵥ b = 6)
    (f : ℝ → ℕ) :
    ∑ i, f (Row.r4.dim i) = ∑ j, f ((a j : ℝ) + 6 * b j * φ) := by
  unfold dotProduct at aa ab bb
  let E (j) := 4 * (a j*a j) - 28 * (a j*b j) + 52 * (b j*b j) - 4
  have zero : ∑ j, E j = 0 := by
    simp only [E, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, n, aa, ab, bb]
    decide
  have shape (j : J) := (excess _ _ (ha j) (hb j) (hn j)).2
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (excess _ _ (ha i) (hb i) (hn i)).1)).mp
      zero j (Finset.mem_univ _))
  have term (j : J) : (f ((a j : ℝ) + 6 * b j * φ) : ℤ) =
      (1 - b j*b j) * f 1 + (4 * (b j*b j) - a j*b j) * f (3 + 6 * φ) +
      (a j*b j - 3 * (b j*b j)) * f (4 + 6 * φ) := by
    rcases shape j with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ <;> norm_num [x,y]
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sum, Nat.cast_sum]
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, n, ab, bb]
  change (∑ i : Fin 8, (f (Row.r4.dim i) : ℤ)) = _
  norm_num [Fin.sum_univ_succ,Row.dim,Row.a,Row.b]
  ring

theorem realizes [Fintype (SimpleClass C)] (hm : h.m = candidate 1 2)
    (F : Matrix (Fin 4) (SimpleClass C) ℤ) (nn : ∀ i j, 0 ≤ F i j)
    (gram : F * Fᵀ = Model.r4.leftGram)
    (dims : ∀ j, fusionFPDim ℂ j.rep = ∑ i, (F i j : ℝ) * φ ^ rank4.height i) :
    ∃ e, Row.r4.Realizes (C := C) e := by
  have n : Fintype.card (SimpleClass C) = 8 := by
    rw [← Nat.card_eq_fintype_card,h.rank,hm]; decide +kernel
  have g (i j : Fin 4) : F i ⬝ᵥ F j = Model.r4.leftGram i j :=
    congrArg (fun B => B i j) gram
  have sym : F 2 = F 1 := by
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp only [sub_dotProduct, dotProduct_sub, g]
    decide +kernel
  let a := F 0 + F 3
  have aa : a ⬝ᵥ a = 84 := by
    simp only [a,add_dotProduct,dotProduct_add,g]
    decide +kernel
  have ab : a ⬝ᵥ F 1 = 66 := by
    simp only [a,add_dotProduct,g]
    decide +kernel
  have bb : F 1 ⬝ᵥ F 1 = 54 := (g 1 1).trans (by decide +kernel)
  have d (j) : fusionFPDim ℂ j.rep = (a j : ℝ) + ((2 * F 1 j : ℤ) : ℝ) * φ := by
    rw [dims, Fin.sum_univ_four]
    simp [rank4, sym, a]; ring
  choose b eq using fun j => divisible h hm j (a j) (F 1 j) (d j)
  have scale : F 1 = (3 : ℤ) • b := funext eq
  rw [scale,dotProduct_smul,smul_eq_mul] at ab
  rw [scale,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at bb
  have ha (j) : 0 ≤ a j := add_nonneg (nn 0 j) (nn 3 j)
  have hb (j) : 0 ≤ b j := by have := nn 1 j; have := eq j; omega
  have dim (j) : fusionFPDim ℂ j.rep = (a j : ℝ) + 6 * b j * φ := by
    rw [d,eq]; push_cast; ring
  have hn (j) (z : b j = 0) (e : a j = 0) : False := by
    have t := fusionFPDim_rep_pos ℂ j
    simp [dim,z,e] at t
  obtain ⟨e,he⟩ := identify Row.r4.dim (fun j => (a j : ℝ) + 6 * b j * φ)
    (histogram n a b ha hb hn aa (by omega) (by omega))
  exact ⟨e,fun i => (dim _).trans (he i)⟩

end RankFour
end CatLib.MoritaClassification.HeckeCenter
