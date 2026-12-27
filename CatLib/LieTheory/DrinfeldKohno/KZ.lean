/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, KZ/MalcevIsoFlat, KZ/HolonomyFormula/Series,
Topology/Knot/Kontsevich/KZOneForm, StatementNotions/FlatOneForm/KnizhnikZamolodchikov.
-/
module

public import CatLib.LieTheory.DrinfeldKohno
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Logarithmic forms of the universal KZ connection -/

@[expose] public section
noncomputable section
open scoped Topology

namespace CatLib.LieTheory.KZ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The logarithmic differential of the difference of two coordinates. -/
def oneForm (i j : ι) (z : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  (z i - z j)⁻¹ • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i -
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j)

omit [DecidableEq ι] in
/-- A local primitive of each logarithmic differential near a configuration. -/
theorem exists_log_primitive (z : ι → ℂ) (hz : Function.Injective z) {i j : ι}
    (h : i ≠ j) : ∃ F : (ι → ℂ) → ℂ, ∀ᶠ w in 𝓝 z,
      HasFDerivAt F (oneForm i j w) w := by
  set L : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i -
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j with hL
  have hne := sub_ne_zero.2 (hz.ne h)
  set c : ℂ := (z i - z j)⁻¹ with hc
  refine ⟨fun w => Complex.log (c * L w), ?_⟩
  have hcont : Continuous fun w => c * L w := continuous_const.mul L.continuous
  have h1 : c * L z = 1 := by simp [hL, hc, inv_mul_cancel₀ hne]
  filter_upwards [hcont.continuousAt.preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds (h1.symm ▸ Complex.one_mem_slitPlane))] with w hw
  have hw' : w i - w j ≠ 0 := fun he => Complex.slitPlane_ne_zero hw
    (by simp [hL, he])
  refine ((L.hasFDerivAt (x := w)).const_mul c |>.clog hw).congr_fderiv ?_
  ext u
  simp [oneForm, hL, hc]
  field_simp

variable {n : ℕ}

private abbrev IncreasingPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- An ordered pair without its order, when its entries differ. -/
private def toIncreasing (p : Fin n × Fin n) : Option (IncreasingPair n) :=
  if h : p.1 < p.2 then some ⟨p, h⟩
  else if h' : p.2 < p.1 then some ⟨(p.2, p.1), h'⟩ else none

/-- The two ordered pairs over a pair `i < j`. -/
private theorem filter_toIncreasing (q : IncreasingPair n) :
    Finset.univ.filter (fun p : Fin n × Fin n => toIncreasing p = some q) =
      {q.1, (q.1.2, q.1.1)} := by
  obtain ⟨⟨i, j⟩, hij⟩ := q
  ext ⟨a, b⟩
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, Prod.mk.injEq, toIncreasing]
  split_ifs with h h'
  · simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨Or.inl, fun h'' => h''.resolve_right (by rintro ⟨rfl, rfl⟩; exact lt_asymm h hij)⟩
  · simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨fun h'' => Or.inr ⟨h''.2, h''.1⟩,
      fun h'' => (h''.resolve_left (by rintro ⟨rfl, rfl⟩; exact h hij)).symm⟩
  · simp only [false_iff, not_or]
    exact ⟨fun e => h (e.1 ▸ e.2 ▸ hij), fun e => h' (e.1 ▸ e.2 ▸ hij)⟩

/-- A sum over ordered pairs that vanishes on the diagonal, folded onto the pairs `i < j`. -/
private theorem sum_increasingPair {M : Type*} [AddCommMonoid M] (g : Fin n → Fin n → M)
    (hd : ∀ i, g i i = 0) :
    ∑ p : Fin n × Fin n, g p.1 p.2 =
      ∑ q : IncreasingPair n, (g q.1.1 q.1.2 + g q.1.2 q.1.1) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ toIncreasing, Fintype.sum_option,
    Finset.sum_eq_zero (fun p hp => ?_), zero_add]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [filter_toIncreasing, Finset.sum_pair fun e => q.2.ne (Prod.ext_iff.1 e).1]
  · obtain ⟨a, b⟩ := p
    rw [Finset.mem_filter] at hp
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hp.2 (by simp [toIncreasing, h])
    · exact hd a
    · exact absurd hp.2 (by simp [toIncreasing, h, h.not_gt])

open DrinfeldKohno

/-- The universal KZ form, written in coordinate coefficients. -/
def form (z u : ι → ℂ) : DrinfeldKohno.Algebra ℂ ι :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ i, u i • coefficient (residue ℂ) z i

/-- The coordinate expression of the KZ form agrees with the logarithmic sum over chords. -/
theorem form_eq (z u : Fin n → ℂ) :
    form z u = ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * oneForm p.1.1 p.1.2 z u) • gen ℂ p.1.1 p.1.2 p.2.ne := by
  have hsum (i : Fin n) :
      u i • coefficient (residue ℂ) z i =
        ∑ j, (u i * (z i - z j)⁻¹) • residue ℂ i j := by
    simp only [coefficient, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp
  unfold form
  simp_rw [hsum]
  rw [← Fintype.sum_prod_type' (fun i j => (u i * (z i - z j)⁻¹) • residue ℂ i j),
    sum_increasingPair (fun i j => (u i * (z i - z j)⁻¹) • residue ℂ i j) (fun i => by simp), Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [residue_comm ℂ p.1.2 p.1.1, residue_of_ne ℂ p.2.ne, ← add_smul, smul_smul]
  congr 2
  simp [oneForm]
  rw [← neg_sub (z p.1.1), inv_neg]
  ring

/-- Flatness from the infinitesimal braid relations in coordinate form. -/
theorem lie_form_eq_zero (z : ι → ℂ) (hz : Function.Injective z) (u v : ι → ℂ) :
    ⁅form z u, form z v⁆ = 0 := by
  simp only [form, smul_lie, lie_smul, sum_lie, lie_sum]
  suffices h : ∀ i j, ⁅coefficient (residue ℂ) z i, coefficient (residue ℂ) z j⁆ = 0 by
    simp [h]
  intro i j
  rcases eq_or_ne i j with rfl | h
  · exact lie_self _
  · exact bracket_coefficient z hz h

open scoped ContDiff

omit [DecidableEq ι] in
/-- Configurations of distinct points form an open set. -/
theorem isOpen_distinct : IsOpen {q : ι → ℂ | Function.Injective q} := by
  have hh : {q : ι → ℂ | Function.Injective q} = {q | ∀ i j, i ≠ j → q i ≠ q j} := by
    ext q
    exact ⟨fun h i j => (show Function.Injective q from h).ne, fun h i j e =>
      by_contra fun he => h i j he e⟩
  rw [hh]
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

omit [DecidableEq ι] in
/-- Each logarithmic form is holomorphic on the configuration space. -/
theorem contDiffOn_oneForm {i j : ι} (h : i ≠ j) :
    ContDiffOn ℂ ∞ (oneForm i j) {q | Function.Injective q} := by
  have h1 : ContDiffOn ℂ ∞ (fun w : ι → ℂ => (w i - w j)⁻¹)
      {q | Function.Injective q} :=
    ((contDiff_apply ℂ (fun _ : ι => ℂ) i).sub (contDiff_apply ℂ (fun _ : ι => ℂ) j)).contDiffOn.inv
      fun q hq => sub_ne_zero.2 ((show Function.Injective q from hq).ne h)
  exact h1.smul contDiffOn_const

omit [DecidableEq ι] in
/-- The exterior derivative of the logarithmic form vanishes. -/
theorem fderiv_oneForm_comm {i j : ι} {z : ι → ℂ} (h : z i ≠ z j) (u v : ι → ℂ) :
    fderiv ℂ (oneForm i j) z u v = fderiv ℂ (oneForm i j) z v u := by
  have h1 : HasFDerivAt (fun w : ι → ℂ => w i - w j)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i -
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j) z :=
    (hasFDerivAt_apply i z).sub (hasFDerivAt_apply j z)
  have h2 := ((hasDerivAt_inv (sub_ne_zero.2 h)).comp_hasFDerivAt z h1).smul_const
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i -
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j)
  have h3 : fderiv ℂ (oneForm i j) z = _ := h2.fderiv
  rw [h3]
  simp
  ring

/-- Smooth finite coefficient presentation satisfying the Maurer–Cartan equation.
No topology is needed on the infinitesimal braid Lie algebra. -/
theorem form_flat (n : ℕ) :
    IsOpen {z : Fin n → ℂ | Function.Injective z} ∧
      ∃ (m : ℕ) (T : Fin m → DrinfeldKohno.Algebra ℂ (Fin n))
        (f : Fin m → (Fin n → ℂ) → (Fin n → ℂ) →L[ℂ] ℂ),
        (∀ i, ContDiffOn ℂ ∞ (f i) {z | Function.Injective z}) ∧
        ∀ z : Fin n → ℂ, Function.Injective z → ∀ u v : Fin n → ℂ,
          form z u = ∑ i, f i z u • T i ∧
          ∑ i, (fderiv ℂ (f i) z u v - fderiv ℂ (f i) z v u) • T i +
            ⁅form z u, form z v⁆ = 0 := by
  let e := (Fintype.equivFin (IncreasingPair n)).symm
  refine ⟨isOpen_distinct, _, fun i => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    gen ℂ (e i).1.1 (e i).1.2 (e i).2.ne, fun i => oneForm (e i).1.1 (e i).1.2,
    fun i => contDiffOn_oneForm (e i).2.ne, fun z hz u v => ⟨?_, ?_⟩⟩
  · rw [form_eq, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
  · rw [lie_form_eq_zero z hz, add_zero]
    exact Finset.sum_eq_zero fun i _ => by
      rw [fderiv_oneForm_comm (hz.ne (e i).2.ne), sub_self, zero_smul]

end CatLib.LieTheory.KZ
end
