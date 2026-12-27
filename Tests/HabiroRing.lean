/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:09:28 +08:00
-/
import CatLib.Models.SlTwo.Habiro
import CatLib.NumberTheory.Habiro.Interpolation
import CatLib.NumberTheory.Habiro.Formal
import CatLib.NumberTheory.Habiro.Specialization

/-! # Cyclotomic interpolation, specialization and recovery -/

open CatLib CatLib.HabiroRing
open scoped Polynomial LaurentPolynomial

-- The first residue computes evaluation at one, even with torsion coefficients.
example (a : ℕ → (ZMod 4)[X]) :
    eval (1 : ZMod 4) IsOfFinOrder.one (ofSeries a) = Polynomial.aeval (1 : ZMod 4) (a 0) := by
  rw [eval_ofSeries _ _ (N := 1) (by simp)]
  simp

example (p : ℤ[T;T⁻¹]) (ζ : ℂˣ) (hζ : IsOfFinOrder (ζ : ℂ)) :
    eval (ζ : ℂ) hζ (ofLaurent p) = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) ζ p :=
  map_ofLaurent _ _ _ (fun i => by simp) (by simp) p

-- The prime-power values are recovered from the integer Taylor series.
example (x : HabiroRing ℤ) {p e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (p^e)) :
    ∃! u, CyclotomicAdic.ConvergesAtPrime (taylor (1 : ℤ) IsOfFinOrder.one x) ζ p u := by
  simpa only [convergesAtPrime_iff hp he hζ] using
    (show ∃! u, u = eval ζ (hζ.isOfFinOrder (pow_ne_zero _ hp.ne_zero)) x from
      ⟨_, rfl, fun _ h => h⟩)

example (x y : HabiroRing ℤ) (h :
    PowerSeries.map (Int.castRingHom ℚ) (taylor (1 : ℤ) IsOfFinOrder.one x) =
    PowerSeries.map (Int.castRingHom ℚ) (taylor (1 : ℤ) IsOfFinOrder.one y)) :
    ∀ ζ : ℂ, ∀ hζ : IsOfFinOrder ζ, eval ζ hζ x = eval ζ hζ y := by
  rw [map_taylor_one_injective h]
  exact fun _ _ => rfl

example (a : ℕ → ℤ[X]) (k : ℕ) :
    IsIntegral ℤ (∑ i ∈ Finset.range (k+2), Polynomial.aeval (SlTwo.qPhase k 2) (a i) *
        ((1 - SlTwo.qPhase k 2) ^ i * SlTwo.qPhase k (∑ j ∈ Finset.range i, j) *
          (SlTwo.qFactorial k i : ℂ))) := by
  rw [← SlTwo.eval_ofSeries_qFactorial]
  exact isIntegral_eval _ _

example (x y : HabiroRing ℤ) (h : expand 2 x = expand 2 y) : x = y :=
  expand_injective (by decide) h

#print axioms CatLib.HabiroRing.existsUnique_eval_iff
#print axioms CatLib.HabiroRing.isIntegral_eval
#print axioms CatLib.HabiroRing.exists_cyclotomic_expansion
#print axioms CatLib.HabiroRing.convergesAtPrime_iff
#print axioms CatLib.HabiroRing.eq_taylor_of_convergesAtPrime
#print axioms CatLib.HabiroRing.taylor_injective
#print axioms CatLib.HabiroRing.map_taylor_one_injective
#print axioms CatLib.HabiroRing.seriesValue_injective
#print axioms CatLib.HabiroRing.expand_injective
#print axioms CatLib.SlTwo.eq_of_eval_qPhase_eq
#print axioms CatLib.SlTwo.existsUnique_eval_qFactorial
