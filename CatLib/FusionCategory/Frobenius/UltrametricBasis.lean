/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:13:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoordinateExtension
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.IsLUB

/-! # Ultrametric orthonormalization

For a finite maximum of weighted coordinates one can absorb the weights
in the linear maps and use elimination. In §5.5 of Hexagon 2612.01644v2
the more general argument uses spherical completeness of the scalar
field to find a best approximation in each orthonormal span.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module
open scoped NNReal Classical

universe u
variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (v : AbsoluteValue k ℝ≥0) (q : V → ℝ≥0)

/-- Orthogonalization for a norm given by finitely many weighted linear
coordinates. Only the weights used need to belong to the value group. -/
theorem orthonormal_of_weighted_coordinates [Module.Finite k V]
    (hv : IsNonarchimedean v) {ι : Type*} [Fintype ι]
    (f : ι → V →ₗ[k] k) (r : ι → ℝ≥0) (hr : ∀ i, ∃ a, v a = r i)
    (he : ∀ x, q x = Finset.univ.sup fun i => r i * v (f i x))
    (hp : ∀ x, x ≠ 0 → 0 < q x) :
    ∃ (n : ℕ) (a : Basis (Fin n) k V),
      ∀ x, q x = Finset.univ.sup fun i => v (a.repr x i) := by
  choose c hc using hr
  let j := LinearMap.pi (fun i => c i • f i)
  let s (x : ι → k) := Finset.univ.sup fun i => v (x i)
  have hs (x : ι → k) : s x =
      Finset.univ.sup fun i => v ((Pi.basisFun k ι).repr x i) := by simp [s]
  have hq (x : V) : q x = s (j x) := by
    simp only [he, s, j, LinearMap.pi_apply, LinearMap.smul_apply, smul_eq_mul, map_mul, hc]
  have hj : Function.Injective j := by
    intro x y h
    by_contra hn
    have ht := hp _ (sub_ne_zero.mpr hn)
    rw [hq, map_sub, h, sub_self, CoordinateExtension.norm_zero v s _ hs] at ht
    exact lt_irrefl _ ht
  obtain ⟨n, b, hb⟩ := orthonormal_of_injective v hv s _ hs j hj
  exact ⟨n, b, fun x => (hq x).trans (hb x)⟩

/-- In particular the maximum of absolute values of linear coordinates
admits an orthonormal basis, even if the coordinate list is redundant. -/
theorem orthonormal_of_finite_max [Module.Finite k V]
    (hv : IsNonarchimedean v) {ι : Type*} [Fintype ι] (f : ι → V →ₗ[k] k)
    (he : ∀ x, q x = Finset.univ.sup fun i => v (f i x))
    (hp : ∀ x, x ≠ 0 → 0 < q x) :
    ∃ (n : ℕ) (a : Basis (Fin n) k V),
      ∀ x, q x = Finset.univ.sup fun i => v (a.repr x i) := by
  apply orthonormal_of_weighted_coordinates v q hv f (fun _ => 1)
    (fun _ => ⟨1, map_one v⟩) _ hp
  simpa only [one_mul] using he

/-- Ball-intersection formulation of spherical completeness for an
ultrametric absolute value. The inequality says that every two balls
are nested. -/
def HasSphericalCompleteness : Prop :=
  ∀ {I : Type u} (c : I → k) (r : I → ℝ≥0),
    (∀ i j, v (c i - c j) ≤ max (r i) (r j)) → ∃ a, ∀ i, v (a - c i) ≤ r i

/-- For a real-valued absolute value it suffices to intersect decreasing
sequences of balls. The radii need not tend to zero. -/
theorem HasSphericalCompleteness.of_sequences (hv : IsNonarchimedean v)
    (hs : ∀ (c : ℕ → k) (r : ℕ → ℝ≥0), Antitone r →
      (∀ i j, i ≤ j → v (c i - c j) ≤ r i) → ∃ a, ∀ i, v (a - c i) ≤ r i) :
    HasSphericalCompleteness v := by
  intro I c r hr
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨0, isEmptyElim⟩
  | inr h =>
    obtain ⟨u, hu, ht, hmem⟩ := exists_seq_tendsto_sInf (Set.range_nonempty r)
      (OrderBot.bddBelow _)
    choose j hj using hmem
    obtain ⟨a, ha⟩ := hs (fun n => c (j n)) u hu (fun m n hmn => by
      exact (hr (j m) (j n)).trans_eq (by rw [hj, hj, max_eq_left (hu hmn)]))
    refine ⟨a, fun i => ?_⟩
    by_contra! hi
    have hlt := lt_of_le_of_lt
      (csInf_le (OrderBot.bddBelow _) (Set.mem_range_self i)) hi
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const hlt).exists
    have e := hv (a - c (j n)) (c (j n) - c i)
    rw [sub_add_sub_cancel] at e
    have he := hr (j n) i
    rw [hj] at he
    exact e.not_gt (max_lt ((ha n).trans_lt hn) (he.trans_lt (max_lt hn hi)))

/-- Multiplicative notation for a nonarchimedean vector-space norm. -/
structure UltrametricNormLaws : Prop where
  pos : ∀ x, x ≠ 0 → 0 < q x
  scalar : ∀ (a : k) (x : V), q (a • x) = v a * q x
  add : ∀ x y, q (x + y) ≤ max (q x) (q y)

namespace UltrametricNormLaws
variable {v q} (h : UltrametricNormLaws v q)
include h

theorem zero : q 0 = 0 := by simpa using h.scalar 0 (0 : V)

theorem neg (x : V) : q (-x) = q x := by
  have e : v (-1) = 1 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← map_pow, neg_sq, one_pow, map_one, one_pow]
  simpa only [neg_one_smul, e, one_mul] using h.scalar (-1) x

theorem sub (x y : V) : q (x - y) ≤ max (q x) (q y) := by
  rw [sub_eq_add_neg]
  exact (h.add x (-y)).trans_eq (by rw [h.neg])

variable {n : ℕ} (b : Fin n → V)
    (hb : ∀ a : Fin n → k, q (∑ i, a i • b i) = Finset.univ.sup fun i => v (a i))
include hb

/-- The balls of approximants in an orthonormal span intersect coordinatewise. -/
theorem best_approximation (hc : HasSphericalCompleteness v) (x : V) :
    ∃ y ∈ Submodule.span k (Set.range b),
      ∀ z ∈ Submodule.span k (Set.range b), q (x - y) ≤ q (x - z) := by
  let S (a : Fin n → k) := ∑ i, a i • b i
  let r (a : Fin n → k) := q (x - S a)
  have diff (a d : Fin n → k) :
      q (S a - S d) = Finset.univ.sup fun i => v (a i - d i) := by
    simpa only [S, sub_smul, Finset.sum_sub_distrib] using hb (fun i => a i - d i)
  have close (i : Fin n) (a d : Fin n → k) : v (a i - d i) ≤ max (r a) (r d) := by
    have e := h.sub (x - S d) (x - S a)
    rw [sub_sub_sub_cancel_left, diff, max_comm] at e
    exact le_trans (Finset.le_sup (f := fun j => v (a j - d j)) (Finset.mem_univ i)) e
  choose a ha using fun i => hc (fun d => d i) r (close i)
  refine ⟨S a, (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨a, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hz
  have e := h.sub (x - S d) (S a - S d)
  rw [sub_sub_sub_cancel_right, diff] at e
  exact e.trans (max_le le_rfl (Finset.sup_le fun i _ => ha i d))

theorem independent : LinearIndependent k b := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have e := hb a
  rw [ha, h.zero] at e
  exact v.eq_zero.mp (nonpos_iff_eq_zero.mp
    ((Finset.le_sup (f := fun j => v (a j)) (Finset.mem_univ i)).trans_eq e.symm))

omit hb in
private theorem orthogonal_residual (S : Submodule k V) {x y : V} (hy : y ∈ S)
    (hm : ∀ z ∈ S, q (x - y) ≤ q (x - z)) (c : k) (z : V) (hz : z ∈ S) :
    q (c • (x - y) + z) = max (q (c • (x - y))) (q z) := by
  have h₁ : q (c • (x - y)) ≤ q (c • (x - y) + z) := by
    by_cases h0 : c = 0
    · rw [h0, zero_smul, h.zero]
      exact bot_le
    have ht := hm _ (S.sub_mem hy (S.smul_mem c⁻¹ hz))
    rw [sub_sub_eq_add_sub, add_sub_right_comm] at ht
    have e := mul_le_mul_right ht (v c)
    rw [← h.scalar, ← h.scalar, smul_add, smul_inv_smul₀ h0] at e
    exact e
  refine le_antisymm (h.add _ _) (max_le h₁ ?_)
  have h₂ := h.sub (c • (x - y) + z) (c • (x - y))
  rw [add_sub_cancel_left, max_eq_left h₁] at h₂
  exact h₂

/-- Any prescribed orthonormal family extends by one vector as long as
its span is proper. -/
theorem extend (hc : HasSphericalCompleteness v) (hr : ∀ x, ∃ c, v c = q x)
    (hne : Submodule.span k (Set.range b) ≠ ⊤) :
    ∃ u : V, ∀ a : Fin (n + 1) → k, q (∑ i, a i • (Fin.cons u b : Fin (n + 1) → V) i) =
      Finset.univ.sup fun i => v (a i) := by
  let S := Submodule.span k (Set.range b)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra! hs
    exact hne (top_unique (fun x _ => hs x))
  obtain ⟨y, hy, hm⟩ := h.best_approximation b hb hc x
  obtain ⟨c, hq⟩ := hr (x - y)
  have hc0 : c ≠ 0 := v.pos_iff.mp (hq.symm ▸ h.pos _ (sub_ne_zero.mpr
    (fun e => hx (e.symm ▸ hy))))
  refine ⟨c⁻¹ • (x - y), fun a => ?_⟩
  let z := ∑ i : Fin n, a i.succ • b i
  have hz : z ∈ S := (Submodule.mem_span_range_iff_exists_fun k).mpr
    ⟨fun i => a i.succ, rfl⟩
  have e := h.orthogonal_residual S hy hm (a 0 * c⁻¹) z hz
  rw [h.scalar, ← hq, ← map_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one] at e
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_smul]
  change q ((a 0 * c⁻¹) • (x - y) + z) = _
  rw [e, show q z = _ from hb (fun i => a i.succ)]
  apply le_antisymm
  · exact max_le (Finset.le_sup (f := fun j => v (a j)) (Finset.mem_univ _))
      (Finset.sup_le fun i _ => Finset.le_sup (f := fun j => v (a j)) (Finset.mem_univ i.succ))
  · apply Finset.sup_le
    intro i _
    cases i using Fin.cases with
    | zero => exact le_max_left _ _
    | succ i =>
      exact le_max_of_le_right
        (Finset.le_sup (f := fun j : Fin n => v (a j.succ)) (Finset.mem_univ i))

omit hb in
/-- Orthonormal bases over a spherically complete field. It suffices for
the norm of each vector to be attained by a scalar. -/
theorem orthonormal_finrank [Module.Finite k V]
    (hc : HasSphericalCompleteness v) (hr : ∀ x, ∃ c, v c = q x) :
    ∃ a : Basis (Fin (finrank k V)) k V,
      ∀ x, q x = Finset.univ.sup fun i => v (a.repr x i) := by
  have aux (m : ℕ) (hm : m ≤ finrank k V) :
      ∃ a : Fin m → V, ∀ c : Fin m → k,
        q (∑ i, c i • a i) = Finset.univ.sup fun i => v (c i) := by
    induction m with
    | zero => exact ⟨Fin.elim0, fun c => by simp [h.zero]⟩
    | succ m ih =>
      obtain ⟨a, ha⟩ := ih (Nat.le_of_succ_le hm)
      have hne : Submodule.span k (Set.range a) ≠ ⊤ := by
        intro hs
        have he := finrank_span_eq_card (h.independent a ha)
        rw [hs, finrank_top, Fintype.card_fin] at he
        omega
      obtain ⟨u, hu⟩ := h.extend a ha hc hr hne
      exact ⟨Fin.cons u a, hu⟩
  obtain ⟨a, ha⟩ := aux _ le_rfl
  let B := basisOfLinearIndependentOfCardEqFinrank' a (h.independent a ha) (Fintype.card_fin _)
  refine ⟨B, fun x => ?_⟩
  have hs : ∑ i, B.repr x i • a i = x := by
    simpa only [B, coe_basisOfLinearIndependentOfCardEqFinrank'] using B.sum_repr x
  exact (congrArg q hs.symm).trans (ha (fun i => B.repr x i))

omit hb in
theorem exists_orthonormal [Module.Finite k V]
    (hc : HasSphericalCompleteness v) (hr : ∀ x, ∃ c, v c = q x) :
    ∃ (n : ℕ) (a : Basis (Fin n) k V),
      ∀ x, q x = Finset.univ.sup fun i => v (a.repr x i) :=
  ⟨finrank k V, h.orthonormal_finrank hc hr⟩

omit hb in
/-- A finite-dimensional subspace admits best approximations. Equivalently,
the infimum defining the quotient norm is attained on each coset. -/
theorem best_in_submodule (hc : HasSphericalCompleteness v) (hr : ∀ x, ∃ c, v c = q x)
    (S : Submodule k V) [Module.Finite k S] (x : V) :
    ∃ y ∈ S, ∀ z ∈ S, q (x - y) ≤ q (x - z) := by
  have hS : UltrametricNormLaws v (fun y : S => q y) :=
    ⟨fun y hy => h.pos y (by simpa using hy), fun c y => h.scalar c y, fun a b => h.add a b⟩
  obtain ⟨m, a, ha⟩ := hS.exists_orthonormal hc (fun y => hr y)
  let b : Fin m → V := fun i => (a i : V)
  have hb (c : Fin m → k) : q (∑ i, c i • b i) = Finset.univ.sup fun i => v (c i) := by
    have e := ha (∑ i, c i • a i)
    simpa [b, Submodule.coe_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply] using e
  have hs : Submodule.span k (Set.range b) = S := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (a i).property
    · intro z hz
      refine (Submodule.mem_span_range_iff_exists_fun k).mpr
        ⟨fun i => a.repr ⟨z,hz⟩ i, ?_⟩
      simpa only [b, map_sum, map_smul, Submodule.subtype_apply] using
        congrArg S.subtype (a.sum_repr ⟨z,hz⟩)
  simpa only [hs] using h.best_approximation b hb hc x

omit hb
variable {W : Type*} [AddCommGroup W] [Module k W] [Module.Finite k V]
    (hc : HasSphericalCompleteness v) (hr : ∀ x, ∃ c, v c = q x)
    (f : V →ₗ[k] W) (hf : Function.Surjective f)
include hc hr hf

/-- Every fiber has a representative attaining the least norm in it. -/
theorem minimal_lift (x : W) :
    ∃ z : V, f z = x ∧ ∀ y, f y = x → q z ≤ q y := by
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨t, ht, hm⟩ := h.best_in_submodule hc hr (LinearMap.ker f) a
  refine ⟨a - t, by rw [map_sub, LinearMap.mem_ker.mp ht, sub_zero], ?_⟩
  intro y hy
  have e := hm (a - y) (by rw [LinearMap.mem_ker, map_sub, hy, sub_self])
  rwa [sub_sub_cancel] at e

/-- The quotient norm is a vector-space norm and its values are attained. -/
theorem quotient_norm :
    ∃ r : W → ℝ≥0, UltrametricNormLaws v r ∧ (∀ x, ∃ c, v c = r x) ∧
      (∀ z, r (f z) ≤ q z) ∧ ∀ x, ∃ z, f z = x ∧ q z = r x := by
  choose s hs hm using h.minimal_lift hc hr f hf
  refine ⟨fun x => q (s x), ?_, fun x => hr (s x),
    fun z => hm _ z rfl, fun x => ⟨s x, hs x, rfl⟩⟩
  constructor
  · intro x hx
    exact h.pos _ (fun e => hx (by rw [← hs x, e, map_zero]))
  · intro a x
    apply le_antisymm
    · rw [← h.scalar]
      exact hm _ _ (by rw [map_smul, hs])
    · by_cases ha : a = 0
      · rw [ha, map_zero, zero_mul]
        exact bot_le
      have e := hm x (a⁻¹ • s (a • x)) (by rw [map_smul, hs, inv_smul_smul₀ ha])
      exact (mul_le_mul_right e (v a)).trans_eq
        (by rw [← h.scalar, smul_inv_smul₀ ha])
  · intro x y
    exact (hm _ (s x + s y) (by rw [map_add, hs, hs])).trans (h.add _ _)

/-- An orthonormal quotient basis. The quotient map is contractive, and
each target vector has a lift of the same size. -/
theorem quotient_basis [Module.Finite k W] :
    ∃ b : Basis (Fin (finrank k W)) k W,
      (∀ z, (Finset.univ.sup fun i => v (b.repr (f z) i)) ≤ q z) ∧
      ∀ x, ∃ z, f z = x ∧ q z ≤ Finset.univ.sup fun i => v (b.repr x i) := by
  obtain ⟨r, hnorm, hval, hle, hm⟩ := h.quotient_norm hc hr f hf
  obtain ⟨b, hb⟩ := hnorm.orthonormal_finrank hc hval
  refine ⟨b, fun z => (hb _).symm.le.trans (hle z), fun x => ?_⟩
  obtain ⟨z, hz, he⟩ := hm x
  exact ⟨z, hz, (he.trans (hb x)).le⟩

end UltrametricNormLaws
end CatLib.Frobenius
