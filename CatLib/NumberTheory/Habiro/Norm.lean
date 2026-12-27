/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:39:27 +08:00
-/
module

public import CatLib.NumberTheory.Habiro.Laurent
public import CatLib.NumberTheory.CyclotomicNormBounds

/-! # Squared norms of Habiro and Laurent values
-/

@[expose] public section
noncomputable section
namespace CatLib.HabiroRing
open CyclotomicMean Polynomial
open scoped LaurentPolynomial

variable {n : ℕ} [NeZero n] {a b : ℂ}

/-- At an nth root, a Habiro value belongs to the cyclotomic order of
conductor n even when the root has smaller order. -/
theorem eval_mem_cyclotomic (h : a ^ n = 1) (x : HabiroRing ℤ) :
    eval a (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos n, h⟩) x ∈ R n :=
  (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (root_mem h))) (eval_mem_adjoin _ x)

/-- An integer squared norm of a Habiro value is independent of the
choice of primitive root of the same order. -/
theorem norm_sq_eval_eq_int (ha : IsPrimitiveRoot a n) (hb : IsPrimitiveRoot b n)
    (x : HabiroRing ℤ) {c : ℤ}
    (h : ‖eval a (ha.isOfFinOrder (NeZero.ne n)) x‖ ^ 2 = c) :
    ‖eval b (hb.isOfFinOrder (NeZero.ne n)) x‖ ^ 2 = c := by
  have hn := NeZero.pos n
  obtain ⟨σ,rfl⟩ := exists_complex_lift_of_minpoly_root (ha.isIntegral hn)
    (show aeval b (minpoly ℤ a) = 0 by
      rw [← cyclotomic_eq_minpoly ha hn, cyclotomic_eq_minpoly hb hn]
      exact minpoly.aeval ..)
  have e := map_eval (σ.toAlgHom.restrictScalars ℤ) (ha.isOfFinOrder hn.ne')
    (hb.isOfFinOrder hn.ne') x
  exact e ▸ norm_sq_eq_int hn (eval_mem_cyclotomic ha.pow_eq_one x) h σ

/-- Laurent specializations have the same propagation property. -/
theorem norm_sq_laurent_eq_int {u v : ℂˣ} (hu : IsPrimitiveRoot (u:ℂ) n)
    (hv : IsPrimitiveRoot (v:ℂ) n) (f : ℤ[T;T⁻¹]) {c : ℤ}
    (h : ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u f‖ ^ 2 = c) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) v f‖ ^ 2 = c := by
  have e (z : ℂˣ) (hz : IsPrimitiveRoot (z:ℂ) n) :
      eval (z:ℂ) (hz.isOfFinOrder (NeZero.ne n)) (ofLaurent f) =
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z f :=
    map_ofLaurent _ _ _ (fun i => by simp) (by simp) _
  rw [← e v hv]
  rw [← e u hu] at h
  exact norm_sq_eval_eq_int hu hv _ h

end CatLib.HabiroRing
