/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:39:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OpenChart
public import CatLib.FusionCategory.Frobenius.AffineOccurrences

/-! # Degrees of places on a curve over the affine chart

An arbitrary map from the coordinate ring into the function field
induces an embedding into the full field of constants. Even at a pole,
the Frobenius action on algebraic constants determines the absolute
degree of the place.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension

variable {R F k K L J : Type} [CommRing R] [Field F] [Finite F] [Field k] [Finite k]
    [Field K] [Field L] {P : NormalExtension R} {t : ℕ}

omit [Finite F] in
open Polynomial in
theorem map_constants [Algebra F K] (x : k →+* K)
    (full : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K)) :
    ∃ i : k →+* F, ∀ a, algebraMap F K (i a) = x a := by
  let := Fintype.ofFinite k
  have mem (a : k) : x a ∈ Set.range (algebraMap F K) := by
    apply full
    refine ⟨X ^ Fintype.card k - X,
      FiniteField.X_pow_card_sub_X_ne_zero F Fintype.one_lt_card,?_⟩
    rw [map_sub,map_pow,aeval_X,← map_pow,FiniteField.pow_card,sub_self]
  choose i hi using mem
  have inj := (algebraMap F K).injective
  exact ⟨{ toFun := i
           map_one' := inj (by rw [hi,map_one,map_one])
           map_zero' := inj (by rw [hi,map_zero,map_zero])
           map_add' := fun a b => inj (by rw [hi,map_add,map_add,hi,hi])
           map_mul' := fun a b => inj (by rw [hi,map_mul,map_mul,hi,hi]) },hi⟩

omit [Finite k] in
theorem relative_degree (i : k →+* F) : ∃ d : ℕ+, Nat.card F = Nat.card k ^ d.val := by
  let := i.toAlgebra
  have : FiniteDimensional k F := Module.Finite.of_finite
  exact ⟨⟨_,Module.finrank_pos (R := k) (M := F)⟩,Module.natCard_eq_pow_finrank⟩

theorem valuation_mem (i : k →+* L) (v : ValuationSubring L) (a : k) : i a ∈ v := by
  let := i.toAlgebra
  by_cases e : a = 0
  · simp [e]
  exact (v.valuation_le_one_iff _).mp (FiniteField.valuation_algebraMap_eq_one v.valuation a e).le

theorem Constants.degree_of_residue (C : Constants P k)
    (y : P.S →+* L) (w : ValuationSubring L) {n : ℕ} {b : P.G}
    (h : ∀ s, y s ∈ w → w.valuation (y (b • s) - y s ^ (Nat.card k ^ n)) < 1) :
    C.degree b = frobenius ^ n := by
  apply (profinitePower k).injective
  apply AlgEquiv.ext
  intro a
  rw [profinitePower_at]
  by_contra ne
  have m : y (C.i a) ∈ w := by
    rw [← w.valuation_le_one_iff]
    by_cases z : a = 0
    · simp [z]
    exact (value_of_constant (y.comp C.i) w a z).le
  have e := value_of_constant (y.comp C.i) w _ (sub_ne_zero.mpr ne)
  rw [map_sub,RingHom.comp_apply,RingHom.comp_apply,C.acts,map_pow,map_pow] at e
  exact (h _ m).ne e

variable {M : NormalExtension (MvPolynomial J k)} {D : MvPolynomial J k} {b : M.G}

theorem occurs_of_residue (t : ℕ) [Fact t.Prime] [CharP k t]
    (y : M.S →+* L) {d : ℕ+} (nz : y (algebraMap _ _ D) ≠ 0)
    (act : ∀ s, y (b • s) = y s ^ (Nat.card k ^ d.val)) : M.Occurs D t d b := by
  let j := algebraMap L (AlgebraicClosure L)
  let z := j.comp y
  let := (z.comp ((algebraMap (MvPolynomial J k) M.S).comp MvPolynomial.C)).toAlgebra
  let i : Ext k t d →ₐ[k] AlgebraicClosure L := IsAlgClosed.lift
  refine ⟨_,inferInstance,i.toRingHom,z,(map_ne_zero_iff _ j.injective).mpr nz,
    fun a => (i.commutes a).symm,fun s => ?_⟩
  rw [FiniteField.natCard_extension]
  exact (congrArg j (act s)).trans (map_pow _ _ _)

end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
