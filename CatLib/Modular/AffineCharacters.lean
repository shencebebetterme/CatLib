/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:47:56 +08:00
-/
module

public import CatLib.Modular.LatticeCharacter
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Affine Weyl orbits and evaluations of the weight algebra

Use the coefficient model `P →₀ ℂ` for the group algebra of the weight lattice.
The proof works for any finite group acting by isometries of the pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Module Complex Finsupp Multiplicative

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (κ : ℝ)
  {P : Submodule ℤ V}

/-- The character of the weight lattice represented by `x` at level `κ`. -/
def weightExponential (x : P) : Multiplicative P →* ℂ where
  toFun a := Complex.exp ((B x (a.toAdd : V) / κ : ℝ) * (2 * (Real.pi : ℂ) * I))
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Submodule.coe_add, map_add, add_div, Complex.ofReal_add,
      add_mul, Complex.exp_add]

/-- Evaluate a finite sum of weight monomials at the torus point represented by `x`. -/
def evalWeight (x : P) : (P →₀ ℂ) →ₗ[ℂ] ℂ :=
  linearCombination ℂ fun a => weightExponential B κ x (ofAdd a)

include hs in
/-- Equality of the two torus characters is precisely congruence modulo
`κ` times the coroot lattice, when `b` is its basis and `P` is the dual. -/
theorem weightExponential_eq_iff {ι : Type*} [Finite ι] (b : Basis ι ℝ V)
    (hn : B.Nondegenerate) (hP : P = B.dualSubmodule (Submodule.span ℤ (Set.range b)))
    (x y : P) :
    weightExponential B κ x = weightExponential B κ y ↔
      κ⁻¹ • ((x : V) - y) ∈ Submodule.span ℤ (Set.range b) := by
  rw [← levelPairing_annihilator b B hn hs, ← hP]
  have aux (a : P) :
      weightExponential B κ x (ofAdd a) = weightExponential B κ y (ofAdd a) ↔
      Complex.exp ((B ((x : V) - y) a / κ : ℝ) * (2 * (Real.pi : ℂ) * I)) = 1 := by
    simp only [weightExponential, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Complex.exp_eq_exp_iff_exp_sub_eq_one, ← sub_mul, ← Complex.ofReal_sub,
      ← sub_div, map_sub, LinearMap.sub_apply]
  constructor
  · exact fun h a ha => (aux ⟨a, ha⟩).mp (DFunLike.congr_fun h _)
  · intro h
    exact MonoidHom.ext fun a => (aux a.toAdd).mpr (h _ a.toAdd.property)

variable {W : Type*} [Group W] [MulAction W P]
  (isom : ∀ (w : W) (x y : P), B (w • x : P) (w • y : P) = B x y)

include isom in
private theorem evalWeight_move (w : W) (x : P) (f : P →₀ ℂ) :
    evalWeight B κ (w • x) f = evalWeight B κ x (mapDomain (w⁻¹ • ·) f) := by
  unfold evalWeight
  rw [linearCombination_mapDomain]
  congr 2
  funext a
  have h := isom w x (w⁻¹ • a)
  rw [smul_inv_smul] at h
  simp only [Function.comp_apply, weightExponential, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, h]

include isom hs in
/-- A weight polynomial transforming by `ε` retains this law under the entire
affine action. Use `ε = 1` for invariants and the determinant for alternants. -/
theorem evalWeight_affine {ι : Type*} [Finite ι] (b : Basis ι ℝ V)
    (hn : B.Nondegenerate) (hP : P = B.dualSubmodule (Submodule.span ℤ (Set.range b)))
    (ε : W → ℂ) (f : P →₀ ℂ) (hf : ∀ w : W, mapDomain (w⁻¹ • ·) f = ε w • f)
    (w : W) (x y : P) (h : κ⁻¹ • ((y : V) - ↑(w • x : P)) ∈ Submodule.span ℤ (Set.range b)) :
    evalWeight B κ y f = ε w * evalWeight B κ x f := by
  have e : evalWeight B κ y = evalWeight B κ (w • x) := by
    unfold evalWeight
    rw [(weightExponential_eq_iff B hs κ b hn hP _ _).mpr h]
  rw [e, evalWeight_move B κ isom, hf, map_smul, smul_eq_mul]

variable [Fintype W]

/-- If sums of characters agree pointwise, the identity-indexed term of
the second family must occur in the first. Repetitions count with multiplicity. -/
private theorem occurs_of_character_sum {A : Type*} [Monoid A]
    (u v : W → A →* ℂ) (h : ∀ a, ∑ w, u w a = ∑ w, v w a) :
    ∃ w, u w = v 1 := by
  classical
  have hco : (∑ w, single (u w) (1 : ℂ)) = ∑ w, single (v w) (1 : ℂ) := by
    apply (linearIndependent_monoidHom A ℂ)
    simp only [map_sum, linearCombination_single, one_smul]
    funext a
    simpa only [Finset.sum_apply] using h a
  by_contra! hn
  have hv := DFunLike.congr_fun hco (v 1)
  simp only [finsetSum_apply, single_apply, hn, ite_false, Finset.sum_const_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hv
  have hpos : 0 < (Finset.univ.filter fun w => v w = v 1).card :=
    Finset.card_pos.mpr ⟨1, by simp⟩
  exact (Nat.cast_ne_zero.mpr hpos.ne' : ((Finset.univ.filter fun w => v w = v 1).card : ℂ) ≠ 0)
    hv.symm

include isom hs in
/-- The invariant weight polynomials separate affine Weyl orbits. The forward
implication tests the orbit sums of all monomials and applies independence
of characters on `P`, without a regularity assumption on either point. -/
theorem evalWeight_eq_iff_affineOrbit {ι : Type*} [Finite ι] (b : Basis ι ℝ V)
    (hn : B.Nondegenerate) (hP : P = B.dualSubmodule (Submodule.span ℤ (Set.range b)))
    (x y : P) :
    (∀ f : P →₀ ℂ, (∀ w : W, mapDomain (w • ·) f = f) →
      evalWeight B κ x f = evalWeight B κ y f) ↔
    ∃ w : W, κ⁻¹ • ((y : V) - ↑(w • x : P)) ∈ Submodule.span ℤ (Set.range b) := by
  constructor
  · intro he
    have sums (a : Multiplicative P) :
        ∑ w : W, weightExponential B κ (w • x : P) a =
        ∑ w : W, weightExponential B κ (w • y : P) a := by
      let f := ∑ w : W, single (w⁻¹ • a.toAdd) (1 : ℂ)
      have inv (w : W) : mapDomain (w • ·) f = f := by
        unfold f
        rw [mapDomain_finsetSum]
        exact Fintype.sum_equiv (Equiv.mulRight w⁻¹) _ _ fun z => by
          simp [mul_smul]
      have ev (z : P) : evalWeight B κ z f =
          ∑ w : W, weightExponential B κ (w • z : P) a := by
        unfold f
        rw [map_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        have h := evalWeight_move B κ isom w z (single a.toAdd 1)
        rw [mapDomain_single] at h
        rw [← h, evalWeight, linearCombination_single, one_smul, ofAdd_toAdd]
      rw [← ev, ← ev, he f inv]
    obtain ⟨w, hw⟩ := occurs_of_character_sum (fun w : W => weightExponential B κ (w • x : P))
      (fun w : W => weightExponential B κ (w • y : P)) sums
    rw [one_smul] at hw
    exact ⟨w, (weightExponential_eq_iff B hs κ b hn hP _ _).mp hw.symm⟩
  · rintro ⟨w, hw⟩ f hf
    simpa using (evalWeight_affine B hs κ isom b hn hP (fun _ => 1) f
      (fun g => by simp [hf]) w x y hw).symm

/-- Weyl's alternating denominator written as the signed orbit sum of `ρ`. -/
def signedWeightSum (ε : W →* ℂ) (ρ : P) : P →₀ ℂ :=
  ∑ w : W, single (w • ρ) (ε w)

include isom hs in
/-- For the shifted affine action on `λ`, the ratio of alternating sums
at `λ + ρ` and `ρ` changes by the Weyl sign. -/
theorem shiftedDimension_affine {ι : Type*} [Finite ι] (b : Basis ι ℝ V)
    (hn : B.Nondegenerate) (hP : P = B.dualSubmodule (Submodule.span ℤ (Set.range b)))
    (ε : W →* ℂ) (ρ x y : P) (w : W)
    (h : κ⁻¹ • (↑(y + ρ : P) - ↑(w • (x + ρ) : P) : V) ∈ Submodule.span ℤ (Set.range b)) :
    evalWeight B κ (y + ρ) (signedWeightSum ε ρ) / evalWeight B κ ρ (signedWeightSum ε ρ) =
      ε w * (evalWeight B κ (x + ρ) (signedWeightSum ε ρ) /
        evalWeight B κ ρ (signedWeightSum ε ρ)) := by
  have sign (g : W) : mapDomain (g⁻¹ • ·) (signedWeightSum ε ρ) =
      ε g • signedWeightSum ε ρ := by
    unfold signedWeightSum
    rw [mapDomain_finsetSum, Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun z => by
      simp [mul_smul, smul_eq_mul, ← map_mul]
  rw [evalWeight_affine B hs κ isom b hn hP ε _ sign w _ _ h, mul_div_assoc]

end CatLib
