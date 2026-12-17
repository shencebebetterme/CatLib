/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.Grading.GradedFPDimension
public import CatLib.FusionRing.Dimension.PositiveDimensionSums
public import CatLib.FusionRing.Grading.UniversalGrading
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The dimension grading of a weakly integral fusion ring (EGNO §3.5) -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace CatLib
namespace BasedRingData
variable {ι A : Type*} [Ring A] [Fintype ι] (B : BasedRingData ι A)

private theorem nat_of_integer_pos {r : ℝ} (hr : 0 < r) (hint : ∃ n : ℤ, r = (n : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ r = (n : ℝ) := by
  obtain ⟨n, rfl⟩ := hint
  have hn : 0 < n := by exact_mod_cast hr
  exact ⟨n.toNat, by omega, by exact_mod_cast (Int.toNat_of_nonneg hn.le).symm⟩

/-- Every squared basis dimension in a weakly integral fusion ring is a positive integer. -/
theorem fpDim_sq_nat (hu : B.IsUnital) (wi : B.IsWeaklyIntegral) (i : ι) :
    ∃ n : ℕ, 0 < n ∧ B.fpDim (B.basis i) ^ 2 = (n : ℝ) := by
  let h := B.isTransitive_of_unital hu
  let f := B.fpDimRingHom hu h
  let a (j : ι) := B.basis j * B.basis (B.dual j)
  have dim (j : ι) : f (a j) = B.fpDim (B.basis j) ^ 2 := by
    rw [show a j = _ from rfl, map_mul, sq]
    change B.fpDim (B.basis j) * B.fpDim (B.basis (B.dual j)) = _
    rw [B.fpDim_dual]
  have total : ∃ n : ℤ, B.fpDim (a i + ∑ j ∈ univ.erase i, a j) = (n : ℝ) := by
    obtain ⟨n, hn⟩ := wi
    refine ⟨n, ?_⟩
    change f (a i + ∑ j ∈ univ.erase i, a j) = _
    rw [add_comm, sum_erase_add _ _ (mem_univ i), map_sum]
    simp_rw [dim]
    exact hn
  have rest (k) : 0 ≤ B.basis.repr (∑ j ∈ univ.erase i, a j) k := by
    change 0 ≤ B.basis.coord k (∑ j ∈ univ.erase i, a j)
    rw [map_sum]
    exact sum_nonneg fun j _ => B.mul_nonneg j (B.dual j) k
  have integral := (B.integer_dimensions_of_sum hu h (fun k => B.mul_nonneg i (B.dual i) k) rest total).1
  change ∃ n : ℤ, f (a i) = _ at integral
  rw [dim] at integral
  exact nat_of_integer_pos (sq_pos_of_pos (B.fpDim_basis_pos hu h i)) integral

/-- In a nonzero fusion coefficient the product of the three basis dimensions
is a positive integer. It occurs as a positive summand in the square of the
dimension of the product of the two input basis elements. -/
theorem fpDim_triple_nat (hu : B.IsUnital) (wi : B.IsWeaklyIntegral) {i j k : ι}
    (hk : B.coeff i j k ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ B.fpDim (B.basis i) * B.fpDim (B.basis j) * B.fpDim (B.basis k) = (n : ℝ) := by
  let h := B.isTransitive_of_unital hu
  let f := B.fpDimRingHom hu h
  let a := B.basis i * B.basis j
  have pa (t : ι) : 0 ≤ B.basis.repr a t := B.mul_nonneg i j t
  have rem (t : ι) : 0 ≤ B.basis.repr (a - B.basis k) t := by
    rw [map_sub, Finsupp.sub_apply, Module.Basis.repr_self]
    by_cases ht : t = k
    · subst t
      have hn : B.basis.repr a k ≠ 0 := hk
      simpa using (show 0 ≤ B.basis.repr a k - 1 by have := pa k; omega)
    · simpa [Finsupp.single_eq_of_ne ht] using pa t
  obtain ⟨ni, _, ei⟩ := B.fpDim_sq_nat hu wi i
  obtain ⟨nj, _, ej⟩ := B.fpDim_sq_nat hu wi j
  have total : ∃ n : ℤ, B.fpDim (a * B.basis k + a * (a - B.basis k)) = (n : ℝ) := by
    refine ⟨(ni * nj : ℕ), ?_⟩
    change f _ = _
    rw [← mul_add, add_sub_cancel, map_mul]
    change (f (B.basis i * B.basis j)) * f (B.basis i * B.basis j) = _
    rw [map_mul, ← sq, mul_pow]
    change B.fpDim (B.basis i) ^ 2 * B.fpDim (B.basis j) ^ 2 = _
    rw [ei, ej]; push_cast; rfl
  have integral := (B.integer_dimensions_of_sum hu h (B.mul_coords_nonneg pa (B.basis_coords_nonneg k))
    (B.mul_coords_nonneg pa rem) total).1
  change ∃ n : ℤ, f (a * B.basis k) = _ at integral
  simp only [map_mul, a] at integral
  exact nat_of_integer_pos (mul_pos (mul_pos (B.fpDim_basis_pos hu h i) (B.fpDim_basis_pos hu h j))
    (B.fpDim_basis_pos hu h k)) integral

end BasedRingData

/-- The multiplicative group of nonzero rational numbers modulo their squares. -/
abbrev RationalSquareClasses := ℚˣ ⧸ (powMonoidHom (α := ℚˣ) 2).range

namespace RationalSquareClasses

/-- Class of a positive integer as a nonzero rational number modulo squares. -/
def ofNat (n : ℕ) (hn : 0 < n) : RationalSquareClasses :=
  QuotientGroup.mk (Units.mk0 (n : ℚ) (by exact_mod_cast hn.ne'))

theorem ofNat_one : ofNat 1 Nat.zero_lt_one = 1 := by
  change QuotientGroup.mk _ = _
  simp [Units.mk0_one]

theorem ofNat_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ofNat (a*b) (Nat.mul_pos ha hb) = ofNat a ha * ofNat b hb := by
  unfold ofNat
  rw [← QuotientGroup.mk_mul]
  apply congrArg QuotientGroup.mk
  ext
  simp

theorem sq_eq_one (g : RationalSquareClasses) : g ^ 2 = 1 := by
  induction g using QuotientGroup.induction_on with
  | H a =>
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩

theorem eq_of_squarefree {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (sa : Squarefree a)
    (sb : Squarefree b) (eq : ofNat a ha = ofNat b hb) : a = b := by
  have hh : ofNat (a * b) (Nat.mul_pos ha hb) = 1 := by
    rw [ofNat_mul a b ha hb, eq, ← sq, sq_eq_one]
  obtain ⟨q, hq⟩ := (QuotientGroup.eq_one_iff _).mp hh
  have ev := congrArg (fun v : ℚˣ => (v : ℚ)) hq
  have square : IsSquare ((a*b : ℕ) : ℚ) := ⟨(q : ℚ), by simpa [sq] using ev.symm⟩
  have isq := Rat.isSquare_natCast_iff.mp square
  exact Nat.dvd_antisymm (sa.dvd_of_isSquare_mul isq) (sb.dvd_of_isSquare_mul (mul_comm a b ▸ isq))

end RationalSquareClasses

namespace BasedRingData
variable {ι A : Type*} [Ring A] [Fintype ι] (B : BasedRingData ι A)

/-- The group and the squarefree labels of the grading in EGNO 3.5.7. The
inclusion of the group into rational square classes sends each label to its class. -/
structure DimensionGrading where
  group : Subgroup RationalSquareClasses
  grading : B.toPositiveBasis.Grading group
  faithful : grading.IsFaithful
  radicand : group → ℕ
  positive (g) : 0 < radicand g
  squarefree (g) : Squarefree (radicand g)
  rationalClass (g) : RationalSquareClasses.ofNat (radicand g) (positive g) = g.val
  neutral : radicand 1 = 1
  multiple (i : ι) : ∃ m : ℕ, 0 < m ∧
    B.fpDim (B.basis i) = (m : ℝ) * Real.sqrt (radicand (grading.degree i))

theorem DimensionGrading.finite {B : BasedRingData ι A} (D : B.DimensionGrading) :
    Finite D.group := Finite.of_surjective D.grading.degree D.faithful

theorem DimensionGrading.square {B : BasedRingData ι A} (D : B.DimensionGrading)
    (g : D.group) : g ^ 2 = 1 := Subtype.ext (RationalSquareClasses.sq_eq_one g.val)

theorem DimensionGrading.radicand_injective {B : BasedRingData ι A} (D : B.DimensionGrading) :
    Function.Injective D.radicand := by
  intro i j eq
  apply Subtype.ext
  rw [← D.rationalClass i, ← D.rationalClass j]
  congr 1

/-- EGNO 3.5.7. The dimensions of a weakly integral fusion ring define a faithful
grading by a finite elementary abelian 2-subgroup of the rational square classes. -/
theorem exists_dimension_grading (hu : B.IsUnital) (wi : B.IsWeaklyIntegral) :
    Nonempty B.DimensionGrading := by
  let d (i : ι) := B.fpDim (B.basis i)
  choose n pn hn using B.fpDim_sq_nat hu wi
  let degree (i : ι) := RationalSquareClasses.ofNat (n i) (pn i)
  have muldeg (i j k : ι) (hc : B.coeff i j k ≠ 0) : degree k = degree i * degree j := by
    obtain ⟨m, pm, triple⟩ := B.fpDim_triple_nat hu wi hc
    have eq : n i * n j * n k = m ^ 2 := by
      have eq := congrArg (fun x : ℝ => x ^ 2) triple
      simp only [mul_pow, hn] at eq
      exact_mod_cast eq
    have e : (degree i * degree j) * degree k = 1 := calc
      _ = RationalSquareClasses.ofNat (n i * n j * n k) (Nat.mul_pos (Nat.mul_pos (pn i) (pn j)) (pn k)) := by
        rw [RationalSquareClasses.ofNat_mul _ _ (Nat.mul_pos (pn i) (pn j)) (pn k),
          RationalSquareClasses.ofNat_mul _ _ (pn i) (pn j)]
      _ = RationalSquareClasses.ofNat m pm * RationalSquareClasses.ofNat m pm := by
        rw [← RationalSquareClasses.ofNat_mul m m pm pm]
        congr 1
        simpa only [sq] using eq
      _ = 1 := by rw [← sq, RationalSquareClasses.sq_eq_one]
    calc
      degree k = (degree i * degree j * degree k) * degree k := by rw [e, one_mul]
      _ = degree i * degree j := by rw [mul_assoc, ← sq, RationalSquareClasses.sq_eq_one, mul_one]
  obtain ⟨u, hu⟩ := hu
  have du : d u = 1 := by
    change B.fpDim (B.basis u) = _
    rw [hu]
    exact (B.fpDimRingHom ⟨u, hu⟩ (B.isTransitive_of_unital ⟨u, hu⟩)).map_one
  have nu : n u = 1 := by
    have eq := hn u
    change d u ^ 2 = _ at eq
    rw [du, one_pow] at eq
    exact_mod_cast eq.symm
  have eu : degree u = 1 := by
    change RationalSquareClasses.ofNat (n u) _ = _
    conv => lhs; congr; rw [nu]
    exact RationalSquareClasses.ofNat_one
  let E : Subgroup RationalSquareClasses := {
    carrier := Set.range degree
    one_mem' := ⟨u, eu⟩
    mul_mem' := by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, B.coeff i j k ≠ 0 := by
        by_contra! all
        apply B.basis_mul_ne_zero ⟨u, hu⟩ i j
        rw [← B.sum_coeff_smul]; simp [all]
      exact ⟨k, muldeg i j k hk⟩
    inv_mem' := by
      rintro _ ⟨i, rfl⟩
      exact ⟨i, eq_inv_of_mul_eq_one_left (by rw [← sq, RationalSquareClasses.sq_eq_one])⟩ }
  let γ : B.toPositiveBasis.Grading E := {
    degree i := ⟨degree i, ⟨i, rfl⟩⟩
    mul_degree i j k h := Subtype.ext (muldeg i j k h) }
  have hit : γ.IsFaithful := fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩
  choose l m pl pm fac sf using fun i => Nat.sq_mul_squarefree_of_pos (pn i)
  have lclass (i : ι) : RationalSquareClasses.ofNat (l i) (pl i) = degree i := by
    have fac' : m i * m i * l i = n i := by simpa only [sq] using fac i
    have eq : RationalSquareClasses.ofNat (m i * m i * l i) (Nat.mul_pos (Nat.mul_pos (pm i) (pm i)) (pl i)) = degree i := by
      unfold degree
      congr 1
    rw [RationalSquareClasses.ofNat_mul _ _ (Nat.mul_pos (pm i) (pm i)) (pl i),
      RationalSquareClasses.ofNat_mul _ _ (pm i) (pm i), ← sq, RationalSquareClasses.sq_eq_one, one_mul] at eq
    exact eq
  let label (g : E) := l (hit g).choose
  have rep (g : E) : RationalSquareClasses.ofNat (label g) (pl _) = g.val := by
    rw [show RationalSquareClasses.ofNat (label g) _ = _ from lclass (hit g).choose]
    exact congrArg Subtype.val (hit g).choose_spec
  have neutral : label 1 = 1 :=
    RationalSquareClasses.eq_of_squarefree (sf _) squarefree_one ((rep 1).trans RationalSquareClasses.ofNat_one.symm)
  refine ⟨⟨E, γ, hit, label, fun g => pl _, fun g => sf _, rep, neutral, fun i => ?_⟩⟩
  have li : label (γ.degree i) = l i :=
    RationalSquareClasses.eq_of_squarefree (sf _) (sf i) ((rep _).trans (lclass i).symm)
  refine ⟨m i, pm i, ?_⟩
  rw [li]
  have dimpos := B.fpDim_basis_pos ⟨u, hu⟩ (B.isTransitive_of_unital ⟨u, hu⟩) i
  have realfac : (m i : ℝ) ^ 2 * (l i : ℝ) = (n i : ℝ) := by exact_mod_cast fac i
  have q : ((m i : ℝ) * Real.sqrt (l i)) ^ 2 = (n i : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), realfac]
  exact (sq_eq_sq₀ dimpos.le (by positivity)).mp ((hn i).trans q.symm)

/-- Every integral linear combination in a homogeneous component has dimension
in the indicated integer multiple of the square root. -/
theorem DimensionGrading.dimension_homogeneous {B : BasedRingData ι A} (D : B.DimensionGrading)
    (g : D.group) (a : A) (ha : ∀ i, D.grading.degree i ≠ g → B.basis.repr a i = 0) :
    ∃ z : ℤ, B.fpDim a = (z : ℝ) * Real.sqrt (D.radicand g) := by
  choose m _ hm using D.multiple
  refine ⟨∑ i, B.basis.repr a i * (m i : ℤ), ?_⟩
  conv => lhs; rw [← B.basis.sum_repr a, map_sum]
  simp_rw [LinearMap.map_smul, zsmul_eq_mul]
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : D.grading.degree i = g
  · rw [hm, h, mul_assoc]
  · simp [ha i h]

/-- EGNO 3.5.8. A fusion ring of odd integer global dimension is integral. -/
theorem isIntegral_of_odd_globalFPDim (hu : B.IsUnital) {n : ℤ} (odd : Odd n)
    (hn : B.globalFPDim = (n : ℝ)) : B.IsIntegral := by
  obtain ⟨D⟩ := B.exists_dimension_grading hu ⟨n, hn⟩
  let := D.finite
  let := Fintype.ofFinite D.group
  choose m _ hm using D.multiple
  let neutral : ℕ := ∑ i, if D.grading.degree i = 1 then m i ^ 2 else 0
  have comp : B.componentFPDim D.grading 1 = (neutral : ℝ) := by
    unfold componentFPDim neutral
    push_cast
    apply sum_congr rfl
    intro i _
    by_cases hi : D.grading.degree i = 1 <;> simp [hi, hm, D.neutral]
  have total := B.globalFPDim_eq_card_mul_neutral D.grading hu D.faithful
  rw [hn, comp] at total
  have ni : n = (Fintype.card D.group : ℤ) * neutral := by exact_mod_cast total
  have cardodd : Odd (Fintype.card D.group) := by
    rw [ni] at odd
    exact_mod_cast (Int.odd_mul.mp odd).1
  have trivial (g : D.group) : g = 1 := by
    by_contra ne
    have eq : orderOf g = 2 := orderOf_eq_prime (D.square g) ne
    have dvd : 2 ∣ Fintype.card D.group :=
      (congrArg (fun t : ℕ => t ∣ Fintype.card D.group) eq).mp (orderOf_dvd_card (x := g))
    exact (Nat.not_even_iff_odd.mpr cardodd) (even_iff_two_dvd.mpr dvd)
  intro a
  obtain ⟨z, hz⟩ := D.dimension_homogeneous 1 a (fun i h => (h (trivial _)).elim)
  exact ⟨z, by simpa [D.neutral] using hz⟩

end BasedRingData
end CatLib
