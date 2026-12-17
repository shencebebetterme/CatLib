/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.Classification
public import Mathlib.NumberTheory.NumberField.CMField

/-! # Numerical and categorical consequences of the five rank-three fusion rings

The final paragraph of §5 counts the invertible basis elements in each row.
Here the count is also made on tensor-invertible simple objects of the category.
Table 1 determines the sharp global Frobenius–Perron dimension and fusion
multiplicity bounds, including their equality cases.
-/

@[expose] public section
noncomputable section

namespace CatLib.RankThree

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

/-- The labels of the invertible objects in the paper's numbering. -/
def invertibleLabels : Model → Finset (Fin 3)
  | .pointed => Finset.univ
  | .evenSU2Five => {0}
  | _ => {0, 2}

/-- Of the five rows, the even E₆ ring has the largest global FP dimension. -/
theorem sharp_global_dimension (a : Model) :
    (table a).globalFPDim ≤ 6 + 2 * Real.sqrt 3 ∧
    ((table a).globalFPDim = 6 + 2 * Real.sqrt 3 ↔ a = .evenE6) := by
  have he := evenE6_globalFPDim_bounds.1
  rw [evenE6_globalFPDim] at he
  have hs := evenSU2Five_globalFPDim_bounds.2
  cases a <;> simp only [table, pointed_globalFPDim, ising_globalFPDim, repS3_globalFPDim,
    evenE6_globalFPDim, reduceCtorEq, iff_false, le_refl, and_self] <;>
    constructor <;> linarith only [he, hs]

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A categorification can be numbered exactly as its row, with zero at the tensor unit. -/
theorem model_numbering {a : Model} (Q : Categorification (table_laws a).basedRingData ℂ C) :
    ∃ e : Fin 3 ≃ SimpleClass C, e 0 = fusionUnitClass ℂ ∧ categoryTable ℂ e = table a := by
  obtain ⟨g, hg⟩ := (categorification_iff_isomorphic ℂ Q.indices (table_laws a)).mp ⟨Q⟩
  let e := g.trans Q.indices
  have ht : categoryTable ℂ e = table a := by
    funext i j k
    exact (hg i j k).symm
  refine ⟨e, ?_, ht⟩
  have h := (categoryTable_laws ℂ e).1 0 0
  rw [ht, (table_laws a).2.1] at h
  have hu : e.symm (fusionUnitClass ℂ) = 0 := by simpa using h
  exact e.symm_apply_eq.mp hu |>.symm

/-- Global FP dimension determines the based Grothendieck ring of a rank-three category. -/
theorem categorification_iff_globalFPDim_eq (hr : Fintype.card (SimpleClass C) = 3) (a : Model) :
    Nonempty (Categorification (table_laws a).basedRingData ℂ C) ↔
      fusionGlobalFPDim (C := C) ℂ = (table a).globalFPDim := by
  have dim {b : Model} (Q : Categorification (table_laws b).basedRingData ℂ C) :
      fusionGlobalFPDim (C := C) ℂ = (table b).globalFPDim := by
    obtain ⟨e, _, ht⟩ := model_numbering Q
    rw [← categoryTable_globalFPDim ℂ e, ht]
  refine ⟨fun ⟨Q⟩ => dim Q, fun h => ?_⟩
  obtain ⟨b, ⟨Q⟩, _⟩ := grothendieck_ring_classification hr
  have eq : b = a := globalFPDim_injective ((dim Q).symm.trans h)
  exact eq ▸ ⟨Q⟩

/-- The five rows can be read directly from the global FP dimension. The
interval in the cubic row isolates its dimension from the other four. -/
theorem category_dimension_classification (hr : Fintype.card (SimpleClass C) = 3) (a : Model) :
    let D := fusionGlobalFPDim (C := C) ℂ
    Nonempty (Categorification (table_laws a).basedRingData ℂ C) ↔
      match a with
      | .pointed => D = 3
      | .ising => D = 4
      | .repS3 => D = 6
      | .evenE6 => D = 6 + 2 * Real.sqrt 3
      | .evenSU2Five => 9 < D ∧ D < 47/5 := by
  dsimp only
  rw [categorification_iff_globalFPDim_eq hr]
  cases a
  · rw [table, pointed_globalFPDim]
  · rw [table, ising_globalFPDim]
  · rw [table, repS3_globalFPDim]
  · rw [table, evenE6_globalFPDim]
  · constructor
    · intro h
      rw [h]
      exact evenSU2Five_globalFPDim_bounds
    · intro ⟨lo, hi⟩
      obtain ⟨b, hb, _⟩ := grothendieck_ring_classification hr
      have hd := (categorification_iff_globalFPDim_eq hr b).mp hb
      rw [hd] at lo hi ⊢
      cases b <;> first | rfl | (
        simp only [table, pointed_globalFPDim, ising_globalFPDim, repS3_globalFPDim] at lo hi
        linarith only [lo, hi, evenE6_globalFPDim_bounds.1])

/-- The sharp global FP dimension bound and its equality case, intrinsically in the category. -/
theorem category_sharp_global_dimension (hr : Fintype.card (SimpleClass C) = 3) :
    fusionGlobalFPDim (C := C) ℂ ≤ 6 + 2 * Real.sqrt 3 ∧
    (fusionGlobalFPDim (C := C) ℂ = 6 + 2 * Real.sqrt 3 ↔
      Nonempty (Categorification (table_laws .evenE6).basedRingData ℂ C)) := by
  obtain ⟨a, h, _⟩ := grothendieck_ring_classification hr
  have hd := (categorification_iff_globalFPDim_eq hr a).mp h
  refine ⟨hd ▸ (sharp_global_dimension a).1, ?_⟩
  rw [categorification_iff_globalFPDim_eq hr, table, evenE6_globalFPDim]

/-- Every tensor multiplicity of three actual simple classes is at most two. -/
theorem fusionMultiplicity_le_two (hr : Fintype.card (SimpleClass C) = 3)
    (X Y Z : SimpleClass C) : fusionMultiplicity ℂ X.rep Y.rep Z.rep ≤ 2 := by
  obtain ⟨a, ⟨Q⟩, _⟩ := grothendieck_ring_classification hr
  obtain ⟨e, _, ht⟩ := model_numbering Q
  obtain ⟨i, rfl⟩ := e.surjective X
  obtain ⟨j, rfl⟩ := e.surjective Y
  obtain ⟨k, rfl⟩ := e.surjective Z
  change categoryTable ℂ e i j k ≤ 2
  rw [ht]
  exact (show ∀ b i j k, table b i j k ≤ 2 by decide) a i j k

/-- A multiplicity two occurs precisely in the even E₆ categorifications. -/
theorem exists_multiplicity_two_iff (hr : Fintype.card (SimpleClass C) = 3) :
    (∃ X Y Z : SimpleClass C, fusionMultiplicity ℂ X.rep Y.rep Z.rep = 2) ↔
      Nonempty (Categorification (table_laws .evenE6).basedRingData ℂ C) := by
  obtain ⟨a, h, uniq⟩ := grothendieck_ring_classification hr
  obtain ⟨e, _, ht⟩ := model_numbering h.some
  have occur : (∃ i j k, table a i j k = 2) ↔ a = .evenE6 :=
    (show ∀ b, (∃ i j k, table b i j k = 2) ↔ b = .evenE6 by decide) a
  constructor
  · rintro ⟨X, Y, Z, hm⟩
    obtain ⟨i, rfl⟩ := e.surjective X
    obtain ⟨j, rfl⟩ := e.surjective Y
    obtain ⟨k, rfl⟩ := e.surjective Z
    change categoryTable ℂ e i j k = 2 at hm
    rw [ht] at hm
    exact occur.mp ⟨i, j, k, hm⟩ ▸ h
  · intro hE
    obtain ⟨i, j, k, hm⟩ := occur.mpr (uniq _ hE).symm
    exact ⟨e i, e j, e k, show categoryTable ℂ e i j k = 2 by rw [ht, hm]⟩

/-- Tensor invertibility on each of the five rows in the source numbering (§5). -/
theorem model_tensorInvertible_iff (a : Model) (e : Fin 3 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (ht : categoryTable ℂ e = table a) (i : Fin 3) :
    IsTensorInvertible (e i).rep ↔ i ∈ invertibleLabels a := by
  classical
  constructor
  · intro hi
    let := hi.isEquivalence_tensorLeft
    let W := (e i).rep ⊗ (e i).rep
    let : Simple W := simple_obj (tensorLeft (e i).rep) (e i).rep
    let j := e.symm (SimpleClass.of W)
    let t : W ≅ (e j).rep := (SimpleClass.repOfIso W).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply _).symm)
    apply (show ∀ a i j, (∀ k, table a i i k = if k = j then 1 else 0) →
      i ∈ invertibleLabels a by decide) a i j
    intro k
    rw [← ht]
    refine (Linear.homCongr ℂ (Iso.refl (e k).rep) t).finrank_eq.trans ?_
    simp [simpleClass_hom_finrank]
  · intro hi
    have inverse : ∀ a i, i ∈ invertibleLabels a →
        ∀ k, table a i (dual a i) k = (if k = 0 then 1 else 0) ∧
          table a (dual a i) i k = (if k = 0 then 1 else 0) := by decide
    have tensorUnit {l r : Fin 3} (h : ∀ k, table a l r k = if k = 0 then 1 else 0) :
        Nonempty ((e l).rep ⊗ (e r).rep ≅ 𝟙_ C) := by
      obtain ⟨s⟩ := iso_of_simple_multiplicities ℂ ((e l).rep ⊗ (e r).rep) (e 0) (by
        intro X
        obtain ⟨k, rfl⟩ := e.surjective X
        simpa only [← ht, categoryTable, fusionMultiplicity, e.apply_eq_iff_eq] using h k)
      exact ⟨s ≪≫ eqToIso (congrArg SimpleClass.rep hu) ≪≫ fusionUnitClassRepIso ℂ⟩
    exact ⟨(e (dual a i)).rep, tensorUnit (fun k => (inverse a i hi k).1),
      tensorUnit (fun k => (inverse a i hi k).2)⟩

/-- The pointed row has three invertible simples, the near-group rows two,
and the even SU(2)₅ row only the tensor unit. -/
theorem card_tensorInvertible_simples (a : Model)
    (Q : Categorification (table_laws a).basedRingData ℂ C) :
    Nat.card {X : SimpleClass C // IsTensorInvertible X.rep} =
      if a = .pointed then 3 else if a = .evenSU2Five then 1 else 2 := by
  classical
  obtain ⟨e, hu, ht⟩ := model_numbering Q
  let s : ↥(invertibleLabels a) ≃ {X : SimpleClass C // IsTensorInvertible X.rep} :=
    e.subtypeEquiv (fun i => (model_tensorInvertible_iff a e hu ht i).symm)
  rw [← Nat.card_congr s, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (show ∀ b : Model, (invertibleLabels b).card =
      if b = .pointed then 3 else if b = .evenSU2Five then 1 else 2 by decide) a

/-- In the cubic case, the only possible parameters saturate Proposition 4.1. -/
theorem cubic_category_codegrees (P : Parameters) (hc : P.IsCubic)
    (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    P.b = 14 ∧ P.c = 49 ∧ 2*P.c = 7*P.b := by
  obtain ⟨hk, hl, hmn⟩ := cubic_category_parameters P hc e hu ht
  rcases (show (P.m = 1 ∧ P.n = 0) ∨ (P.m = 0 ∧ P.n = 1) by omega) with
    ⟨hm, hn⟩ | ⟨hm, hn⟩ <;> norm_num [Parameters.b, Parameters.c, hk, hl, hm, hn]

/-- Proposition 5.1 for the positive Frobenius–Perron character of every
self-dual rank-three fusion category, including the weakly integral cases. -/
theorem category_twoMomentBound (P : Parameters) (e : Fin 3 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    P.TwoMomentBound (P.dimension 1) (P.dimension 2) := by
  have hr : Fintype.card (SimpleClass C) = 3 := by simpa using (Fintype.card_congr e).symm
  by_cases rat : ∃ q : ℚ, fusionGlobalFPDim (C := C) ℂ = q
  · obtain ⟨q, hq⟩ := rat
    have hqt : (selfDualTable P.k P.l P.m P.n).globalFPDim = q := by
      rw [← ht, categoryTable_globalFPDim, hq]
    have mass : 100 * (1 - 2 * (P.b : ℝ) / P.c) ≤ 40 := by
      rcases P.coefficients_of_rational_globalFPDim q hqt with
        ⟨hk, hl, hn, hm⟩ | ⟨hl, hk, hm, hn⟩
      · rcases (show P.m = 0 ∨ P.m = 1 by omega) with h | h <;>
          norm_num [Parameters.c, Parameters.b, hk, hl, hn, h]
      · rcases (show P.n = 0 ∨ P.n = 1 by omega) with h | h <;>
          norm_num [Parameters.c, Parameters.b, hk, hl, hm, h]
    have hd := P.dimension_equations.2.2.2
    rw [← ht, categoryTable_globalFPDim] at hd
    have bound : 1 + (P.dimension 1)^2 + (P.dimension 2)^2 < 10 := by
      rw [← hd]
      exact lt_of_le_of_lt (category_sharp_global_dimension hr).1
        (evenE6_globalFPDim ▸ evenE6_globalFPDim_bounds.2)
    have hx := P.dimension_character.positive 1
    have hy := P.dimension_character.positive 2
    have extra : 6 ≤ (66 + 18 * (P.dimension 1 + P.dimension 2)) /
        (1 + (P.dimension 1)^2 + (P.dimension 2)^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hx, hy, bound]
    unfold Parameters.TwoMomentBound
    linarith only [mass, extra]
  · obtain ⟨p, hs⟩ := category_admits_spherical hr
    obtain ⟨τ, hτ⟩ := conjugate_spherical_to_FP p hs P e hu ht rat
    exact twoMomentBound_of_conjugate p hs P e hu ht τ hτ

/-- Remark 4.2. The six-moment Fejér bound is attained by mass 9/7 at
one and mass 2/7 at each of the six other seventh roots of unity. -/
theorem six_moment_atom_bound_attained :
    ∃ w r : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, r i = 1 ↔ i = 0) ∧
      w 0 = 9/7 ∧ (∀ i ≠ 0, w i = 2/7) ∧
      moment w r 0 = 3 ∧ ∀ j, 1 ≤ j → j ≤ 6 → moment w r j = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 7
  let z := fun i : Fin 7 => ζ ^ (i : ℕ)
  let w := fun i : Fin 7 => (if i = 0 then (1 : ℝ) else 0) + 2/7
  have hz (i : Fin 7) : Complex.normSq (z i) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    simp [z, norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by decide : 7 ≠ 0)]
  refine ⟨w, fun i => (z i).re, fun i => by dsimp [w]; split <;> norm_num, ?_,
    by norm_num [w], fun i hi => by simp [w, hi], ?_, ?_⟩
  · intro i
    refine ⟨fun h => ?_, fun h => by simp [h, z]⟩
    change (z i).re = 1 at h
    have hn := hz i
    rw [Complex.normSq_apply, h] at hn
    have h1 : z i = 1 := Complex.ext h (by simp only [Complex.one_im]; nlinarith)
    have hd := (hζ.pow_eq_one_iff_dvd (i : ℕ)).mp h1
    apply Fin.ext
    omega
  · norm_num [moment, cosinePower, w, Finset.sum_add_distrib]
  · intro j hj h6
    have hc : j.Coprime 7 := by interval_cases j <;> decide
    have hs : ∑ i : Fin 7, z i ^ j = 0 := by
      have hp (i : Fin 7) : z i ^ j = (ζ ^ j) ^ (i : ℕ) := by
        simp only [z, ← pow_mul, mul_comm]
      simp_rw [hp]
      rw [Fin.sum_univ_eq_sum_range]
      exact (hζ.pow_of_coprime j hc).geom_sum_eq_zero (by decide)
    have hr : ∑ i : Fin 7, (z i ^ j).re = 0 := by
      simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re hs
    simp only [moment, cosinePower_re _ (hz _) j, w, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum, hr, mul_zero, add_zero]
    simp [z]

open IntermediateField in
/-- Remark 4.2. The next even indicator field, of order fourteen, already
contains a cubic field. Its maximal real subfield is the witness. -/
theorem order_fourteen_contains_cubic :
    ∃ L : IntermediateField ℚ (indicatorField ℂ 7), Module.finrank ℚ L = 3 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 14
  let K := ℚ⟮ζ⟯
  have hK : indicatorField ℂ 7 = K := by
    refine le_antisymm (adjoin_le_iff.mpr fun z hz => ?_) ?_
    · obtain ⟨m, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one (show z ^ 14 = 1 from hz)
      exact K.pow_mem (mem_adjoin_simple_self ℚ ζ) m
    · exact adjoin_simple_le_iff.mpr (subset_adjoin ℚ _ hζ.pow_eq_one)
  rw [hK]
  let : IsCyclotomicExtension {14} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (n := 14) (K := ℚ) (L := ℂ) K hζ).mpr rfl
  let := IsCyclotomicExtension.Rat.isCMField K (S := {14}) ⟨14, rfl, by decide⟩
  let R := NumberField.maximalRealSubfield K
  refine ⟨R.toIntermediateField (fun q => SubfieldClass.ratCast_mem R q), ?_⟩
  change Module.finrank ℚ R = 3
  have hk : Module.finrank ℚ K = 6 := by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 14))]
    decide
  have ht := Module.finrank_mul_finrank ℚ R K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two R K, hk] at ht
  omega

/-- At the first excluded near-group parameter m = 3, §5 obtains its optimal
two-moment bound from the polynomial 1 + (4/3)z + z². Here x is the positive
simple FP dimension, D = 2 + x², and the displayed expression is the bound
from 1 + a z + z² after division by its value at one squared. -/
theorem near_group_endpoint_optimal (x : ℝ) (hx : 0 < x) (h : x^2 = 2+3*x)
    (a : ℝ) (ha : 0 ≤ a) :
    let D := 2 + x^2
    let B := fun t : ℝ => (2+t^2+4*t/D+2*(2+x)/D)/(2+t)^2
    B (4/3) ≤ B a ∧ (B (4/3) = B a ↔ a = 4/3) := by
  dsimp only
  rw [h]
  have pos : 0 < 5*(a+2)^2*(3*x+4) := by positivity
  have gap : (2+a^2+4*a/(2+(2+3*x))+2*(2+x)/(2+(2+3*x)))/(2+a)^2 -
      (2+(4/3:ℝ)^2+4*(4/3)/(2+(2+3*x))+2*(2+x)/(2+(2+3*x)))/(2+4/3)^2 =
      (3*a-4)^2*(x+1)/(5*(a+2)^2*(3*x+4)) := by
    field_simp
    ring
  constructor
  · exact sub_nonneg.mp (gap.trans_ge (by positivity))
  · constructor
    · intro he
      rw [he, sub_self] at gap
      have zero := (div_eq_zero_iff.mp gap.symm).resolve_right pos.ne'
      have factor := (mul_eq_zero.mp zero).resolve_right (by positivity)
      have : 3*a-4 = 0 := sq_eq_zero_iff.mp factor
      linarith
    · rintro rfl
      rfl

end CatLib.RankThree
