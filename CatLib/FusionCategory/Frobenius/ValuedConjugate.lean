/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:41:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuationSeparation
public import CatLib.FusionCategory.Frobenius.FiniteDiagrams
public import Mathlib.FieldTheory.Extension

/-! # Choosing an algebraic conjugate preserving a valuation

If no embedding preserved the valuation ring, simultaneous separation
would give an integral element all of whose conjugates are large. Then
the constant coefficient of its minimal polynomial would strictly
dominate every other coefficient, contradicting the original root.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open Polynomial Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {E F L : Type*} [Field E] [Field F] [Field L]

private def Dominant (V : ValuationSubring F) (p : F[X]) : Prop :=
  ∀ i ≠ 0, V.valuation (p.coeff i) < V.valuation (p.coeff 0)

private theorem dominant_roots (V : ValuationSubring F) (s : Multiset F)
    (h : ∀ a ∈ s, a ∉ V) :
    Dominant V (s.map (fun a => X - C a)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i hi
    simp [coeff_one, hi]
  | @cons a s ih =>
    have ha : 1 < V.valuation a := lt_of_not_ge (mt (V.valuation_le_one_iff _).mp
      (h a (Multiset.mem_cons_self ..)))
    let p := (s.map (fun a => X - C a)).prod
    have hp : Dominant V p := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rintro (_ | i) hi
    · exact (hi rfl).elim
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
      coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, Valuation.map_neg, map_mul]
    refine (V.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
    · have he : V.valuation (p.coeff i) ≤ V.valuation (p.coeff 0) := by
        by_cases hh : i = 0
        · exact hh ▸ le_rfl
        exact (hp _ hh).le
      exact he.trans_lt (lt_mul_of_one_lt_left (zero_le.trans_lt (hp 1 one_ne_zero)) ha)
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left (hp _ hi) (zero_lt_one.trans ha)

private theorem no_integral_root (V : ValuationSubring F) {p : F[X]}
    (h : Dominant V p) {x : F} (hx : x ∈ V) (he : p.eval x = 0) : False := by
  have h0 : V.valuation (p.coeff 0) ≠ 0 := (zero_le.trans_lt (h 1 one_ne_zero)).ne'
  have hm : 0 ∈ p.support := mem_support_iff.mpr (V.valuation.ne_zero_iff.mp h0)
  rw [eval, eval₂_eq_sum, Polynomial.sum] at he
  let t (i : ℕ) := (RingHom.id F) (p.coeff i) * x ^ i
  have hv : V.valuation (t 0) = V.valuation (p.coeff 0) := by simp [t]
  have hh := V.valuation.map_sum_eq_of_lt (f := t) hm fun i hi => by
    rw [hv, show t i = p.coeff i * x ^ i from rfl, map_mul, map_pow]
    exact (mul_le_of_le_one_right'
      (pow_le_one₀ zero_le ((V.valuation_le_one_iff _).mpr hx))).trans_lt
        (h _ (by simpa using (mem_sdiff.mp hi).2))
  change ∑ i ∈ p.support, t i = 0 at he
  rw [he, map_zero, hv] at hh
  exact h0 hh.symm

variable [Algebra E F] [Algebra E L]

theorem compare {V : ValuationSubring F} {W : ValuationSubring L}
    (h : ∀ c : E, algebraMap E F c ∈ V ↔ algebraMap E L c ∈ W) (a b : E) :
    V.valuation (algebraMap E F a) < V.valuation (algebraMap E F b) ↔
      W.valuation (algebraMap E L a) < W.valuation (algebraMap E L b) := by
  by_cases hb : b = 0
  · simp [hb]
  have he (x : E) : algebraMap E F x ∈ V.nonunits ↔ algebraMap E L x ∈ W.nonunits := by
    rw [V.mem_nonunits_iff_or, W.mem_nonunits_iff_or, ← map_inv₀, ← map_inv₀, h,
      map_eq_zero_iff _ (algebraMap E F).injective, map_eq_zero_iff _ (algebraMap E L).injective]
  have e := he (a / b)
  rw [V.mem_nonunits_iff, W.mem_nonunits_iff, map_div₀, map_div₀, map_div₀, map_div₀,
    div_lt_one₀ (show 0 < V.valuation (algebraMap E F b) from
      lt_of_le_of_ne zero_le (V.valuation.ne_zero_iff.mpr (by simpa using hb)).symm),
    div_lt_one₀ (show 0 < W.valuation (algebraMap E L b) from
      lt_of_le_of_ne zero_le (W.valuation.ne_zero_iff.mpr (by simpa using hb)).symm)] at e
  exact e

theorem valued_conjugate [Algebra.IsAlgebraic E F] [IsAlgClosed L]
    [Fintype (F →ₐ[E] L)] (V : ValuationSubring F) (W : ValuationSubring L)
    (h : ∀ c : E, algebraMap E F c ∈ V ↔ algebraMap E L c ∈ W) :
    ∃ σ : F →ₐ[E] L, ∀ x, σ x ∈ W ↔ x ∈ V := by
  by_contra hn
  have hh (σ : F →ₐ[E] L) (_ : σ ∈ univ) : ¬ V ≤ W.comap σ.toRingHom := by
    intro hle
    apply hn
    have e : V = W.comap σ.toRingHom := incomparable (E := E)
      (fun c => by rw [h, ValuationSubring.mem_comap, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, σ.commutes]) hle
    exact ⟨σ, fun x => e ▸ Iff.rfl⟩
  obtain ⟨x, hx, hσ⟩ := simultaneous V _ univ hh
  let p := minpoly E x
  have hp : p.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hd : Dominant W (p.map (algebraMap E L)) := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hp.map _)]
    apply dominant_roots
    intro y hy
    have he : aeval y p = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots ((hp.map _).ne_zero)).mp hy
    obtain ⟨σ, rfl⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun z : F => ⟨(Algebra.IsAlgebraic.isAlgebraic z).isIntegral, IsAlgClosed.splits _⟩) he
    exact hσ σ (mem_univ _)
  refine no_integral_root V (p := p.map (algebraMap E F)) ?_ hx ?_
  · intro i hi
    simpa only [coeff_map, compare h] using hd i hi
  · rw [eval_map_algebraMap]
    exact minpoly.aeval E x

theorem Realizable.algebraic {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra.IsAlgebraic E F] {e : K →+* E} {V : ValuationSubring K}
    {W : ValuationSubring E} (R : ValuationSubring F) (he : Realizable e V W)
    (ha : ∀ c : E, algebraMap E F c ∈ R ↔ c ∈ W)
    (hfin : ∀ [Algebra E (Ultra (large E) K)], Finite (F →ₐ[E] Ultra (large E) K)) :
    Realizable ((algebraMap E F).comp e) V R := by
  obtain ⟨φ, hφ, hw⟩ := he.embed
  let : Algebra E (Ultra (large E) K) := φ.toAlgebra
  let : IsAlgClosed (Ultra (large E) K) := closed _
  let : Finite (F →ₐ[E] Ultra (large E) K) := hfin
  let : Fintype (F →ₐ[E] Ultra (large E) K) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ := valued_conjugate (E := E) R (ring (large E) V)
    (fun c => (ha c).trans (hw c).symm)
  refine of_embed (large E) σ.toRingHom ?_ hσ
  exact RingHom.ext fun c => (σ.commutes (e c)).trans (DFunLike.congr_fun hφ c)

end CatLib.Frobenius.ValuedDescent
