/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The three-root argument is adapted from quantum-topology cc485809,
RootSystem/SemisimpleCoprime, for R922–925.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.TripleBond
public import CatLib.HopfAlgebra.Quantum.Cartan.RootReflection
public import CatLib.HopfAlgebra.Quantum.Presentation
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Odd Frobenius orders for semisimple Cartan data -/

@[expose] public section
namespace CatLib.QuantumGroup.CartanDatum
variable {I : Type*} (C : CartanDatum I)

/-- In each component some simple root has squared length two. -/
def IsNormalized : Prop :=
  ∀ S : Finset I, S.Nonempty → (∀ i ∈ S, ∀ j ∉ S, C.A i j = 0) → ∃ i ∈ S, C.d i = 1

/-- An isolated triple bond. -/
def HasFactorG2 : Prop :=
  ∃ i j, C.A i j = -3 ∧ C.A j i = -1 ∧
    ∀ k, k ≠ i → k ≠ j → ¬ C.A i k < 0 ∧ ¬ C.A j k < 0

variable [Fintype I]
omit [Fintype I] in
/-- A combination of three simple roots in which a simple root other than the first two has the
coefficient `1` is not zero. -/
theorem smul_single_add_ne_zero [DecidableEq I] {i j l : I} (hi : l ≠ i) (hj : l ≠ j)
    (x y : ℤ) :
    (x • Pi.single i 1 + y • Pi.single j 1 + (1 : ℤ) • Pi.single l 1 : I → ℤ) ≠ 0 := by
  intro h0
  have h := congrFun h0 l
  simp [hi, hj] at h

/-- In finite type the Cartan integer opposite to `-3` is `-1`, and the symmetrizers of the two
indices are in the ratio `3`. -/
theorem IsFiniteType.cartan_eq_neg_one_of_cartan_eq_neg_three {C : CartanDatum I}
    (hC : C.IsFiniteType) {i j : I} (h : C.A i j = -3) :
    C.A j i = -1 ∧ (C.d j : ℤ) = 3 * C.d i := by
  have hij : i ≠ j := by
    rintro rfl
    rw [C.diag] at h
    norm_num at h
  classical
  have h4 := hC.cartan_mul_cartan_lt_four hij
  have hle := C.offDiag_nonpos j i hij.symm
  have hne : C.A j i ≠ 0 := fun h0 => by
    rw [(C.zero_iff i j).2 h0] at h
    norm_num at h
  rw [h] at h4
  have h1 : C.A j i = -1 := by omega
  refine ⟨h1, ?_⟩
  have hs := C.symm i j
  rw [h, h1] at hs
  linarith

/-- (B1.2) In finite type the two ends of a triple bond are linked to no third index: test the
form on `2 α_i + α_j + α_l` and on `3 α_i + 2 α_j + α_l`. -/
theorem IsFiniteType.not_isLinked_of_cartan_eq_neg_three {C : CartanDatum I}
    (hC : C.IsFiniteType) {i j : I} (h : C.A i j = -3) {l : I} (hi : l ≠ i) (hj : l ≠ j) :
    ¬ C.A i l < 0 ∧ ¬ C.A j l < 0 := by
  classical
  obtain ⟨hji, hd⟩ := hC.cartan_eq_neg_one_of_cartan_eq_neg_three h
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.pos i
  have hdl : (0 : ℤ) < C.d l := by exact_mod_cast C.pos l
  have hil := C.offDiag_nonpos i l hi.symm
  have hjl := C.offDiag_nonpos j l hj.symm
  have hli := C.offDiag_nonpos l i hi
  have hlj := C.offDiag_nonpos l j hj
  constructor
  · intro hlink
    have hlink' : C.A i l < 0 := hlink
    have hli' : C.A l i ≤ -1 := by
      have hne : C.A l i ≠ 0 := fun h0 => hlink'.ne ((C.zero_iff i l).2 h0)
      omega
    have hs := C.symm i l
    have hpos := hC _ (smul_single_add_ne_zero hi hj 2 1)
    rw [rootNorm_smul_single_add, h, hd] at hpos
    nlinarith [mul_nonneg hdl.le (show (0 : ℤ) ≤ -C.A l i - 1 by linarith),
      mul_nonneg hdi.le (show (0 : ℤ) ≤ -C.A j l by linarith),
      mul_nonneg hdi.le (show (0 : ℤ) ≤ -C.A i l - 1 by linarith)]
  · intro hlink
    have hlink' : C.A j l < 0 := hlink
    have hlj' : C.A l j ≤ -1 := by
      have hne : C.A l j ≠ 0 := fun h0 => hlink'.ne ((C.zero_iff j l).2 h0)
      omega
    have hs := C.symm j l
    rw [hd] at hs
    have hpos := hC _ (smul_single_add_ne_zero hi hj 3 2)
    rw [rootNorm_smul_single_add, h, hd] at hpos
    nlinarith [mul_nonneg hdl.le (show (0 : ℤ) ≤ -C.A l j - 1 by linarith),
      mul_nonneg hdi.le (show (0 : ℤ) ≤ -C.A i l by linarith),
      mul_nonneg hdi.le (show (0 : ℤ) ≤ -C.A j l - 1 by linarith)]

/-- (B1.2) In finite type a triple bond is a factor of type `G₂`. -/
theorem IsFiniteType.hasFactorG2_of_cartan_eq_neg_three {C : CartanDatum I}
    (hC : C.IsFiniteType) {i j : I} (h : C.A i j = -3) : C.HasFactorG2 :=
  ⟨i, j, h, (hC.cartan_eq_neg_one_of_cartan_eq_neg_three h).1, fun _ hi hj =>
    hC.not_isLinked_of_cartan_eq_neg_three h hi hj⟩

variable {C} {l : ℕ}

/-- Bound the length of every root string at adjacent nodes. -/
theorem IsFiniteType.edge_lt (hc : C.IsFiniteType) (odd : Odd l) (hl : 1 < l)
    (hg : C.HasFactorG2 → ¬ 3 ∣ l) (i j : I) (hne : i ≠ j) :
    (-C.A i j).toNat < l := by
  classical
  have h := hc.cartan_mul_cartan_lt_four hne
  have a := C.offDiag_nonpos i j hne
  have b := C.offDiag_nonpos j i hne.symm
  by_cases z : C.A j i = 0
  · rw [(C.zero_iff i j).mpr z]; omega
  have hn : C.A j i < 0 := lt_of_le_of_ne b z
  have low : -3 ≤ C.A i j := by nlinarith
  have h3 : C.A i j = -3 → l ≠ 3 := fun e he =>
    hg (hc.hasFactorG2_of_cartan_eq_neg_three e) (dvd_of_eq he.symm)
  obtain ⟨m, hm⟩ := odd
  omega

/-- Any common prime divisor would propagate through an entire component. -/
theorem IsFiniteType.coprime_d (hc : C.IsFiniteType) (hn : C.IsNormalized) (odd : Odd l)
    (hg : C.HasFactorG2 → ¬ 3 ∣ l) (i : I) : l.Coprime (C.d i) := by
  classical
  by_contra h
  obtain ⟨p,hp,hl,hi⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have po : Odd p := by
    by_contra he
    exact (Nat.not_even_iff_odd.mpr odd)
      (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)).trans hl))
  let S := Finset.univ.filter fun j => p ∣ C.d j
  have closed : ∀ j ∈ S, ∀ k ∉ S, C.A j k = 0 := by
    intro j hj k hk
    have hjk : k ≠ j := fun e => hk (e.symm ▸ hj)
    have hkj : ¬ p ∣ C.d k := by simpa [S] using hk
    have hdiv : (p : ℤ) ∣ (C.d k : ℤ) * C.A k j := by
      rw [C.symm]
      exact (Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hj).2).mul_right _
    have hz : (p : ℤ) ∣ C.A k j :=
      ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv).resolve_left
        (fun e => hkj (Int.natCast_dvd_natCast.mp e))
    have hlt := hc.edge_lt po hp.one_lt (fun g e => hg g (e.trans hl)) k j hjk
    have nonpos := C.offDiag_nonpos k j hjk
    have hd : p ∣ (-C.A k j).toNat := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega)]
      exact dvd_neg.mpr hz
    apply (C.zero_iff j k).mpr
    by_contra hne
    exact hlt.not_ge (Nat.le_of_dvd (by omega) hd)
  obtain ⟨j,hj,h1⟩ := hn S ⟨i,by simp [S, hi]⟩ closed
  exact hp.not_dvd_one (h1 ▸ (Finset.mem_filter.mp hj).2)

variable {k : Type*} [Field k] {q : kˣ}

/-- All simple-root parameters have the same order, even for a disconnected diagram. -/
theorem IsFiniteType.primitive_param (hc : C.IsFiniteType) (hn : C.IsNormalized)
    (odd : Odd l) (hg : C.HasFactorG2 → ¬ 3 ∣ l) (hq : IsPrimitiveRoot q l) (i : I) :
    IsPrimitiveRoot (q ^ C.d i) l :=
  hq.pow_of_coprime _ (hc.coprime_d hn odd hg i).symm

/-- The specialization of a normalized semisimple datum at an odd Frobenius order. -/
def frobeniusDatum (hc : C.IsFiniteType) (hn : C.IsNormalized)
    (odd : Odd l) (hl : 1 < l) (hg : C.HasFactorG2 → ¬ 3 ∣ l) (hq : IsPrimitiveRoot q l) :
    Datum k I where
  toCartanDatum := C
  q := q
  admissible i e := by
    have h := IsPrimitiveRoot.coe_units_iff.mpr (hc.primitive_param hn odd hg hq i)
    exact (h.pow_of_coprime 2 (Nat.coprime_two_left.mpr odd)).ne_one hl
      (by rw [sq, (mul_eq_one_iff_eq_inv₀ (q ^ C.d i).ne_zero).mpr e])

end CatLib.QuantumGroup.CartanDatum
