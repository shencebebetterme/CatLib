/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:26:43 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistedDoubleAlgebra
public import CatLib.GroupTheory.TwistedActionAlgebraHom
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Coproduct and counit of the DPR double

The coproduct splits a flux g into ordered factors ab and multiplies the
summand by γ_x(a,b). The counit picks out the trivial flux.
See Witherspoon, *The representation ring of the twisted quantum double of
a finite group*, §1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open TensorProduct
open scoped BigOperators Classical
variable {G k : Type*} [Group G] [Fintype G] [Field k] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "D" => Algebra h n
local notation "E" => basis h n
local notation "T" => (D ⊗[k] D)
local notation "θ" => doubleTheta ω
local notation "γ" => conjugationCochain ω

/-- The term indexed by a in ΔE(g,x) splits g as a(a⁻¹g). -/
def summand (g x a : G) : T :=
  ((γ x a (a⁻¹*g) : kˣ) : k) • (E (a,x) ⊗ₜ[k] E (a⁻¹*g,x))

private theorem summand_mul (g x a t y c : G) :
    summand h n g x a * summand h n t y c =
      if rightConjugation x a = c then
        if rightConjugation x g = t then
          ((θ g x y : kˣ) : k) • summand h n g (x*y) a else 0
      else 0 := by
  by_cases ha : rightConjugation x a = c
  · subst c
    by_cases hg : rightConjugation x g = t
    · subst t
      have coeff := congrArg Units.val (doubleTheta_conjugationCochain h a (a⁻¹*g) x y)
      simp only [Units.val_mul, mul_inv_cancel_left, map_mul, map_inv] at coeff
      simp only [summand, eq_self, ite_true, smul_mul_assoc, mul_smul_comm,
        Algebra.TensorProduct.tmul_mul_tmul, basis_mul, map_mul, map_inv,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
      congr 1
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun r : k => r • E (a,x*y)) coeff
    · simp [rightConjugation] at hg
      simp [summand, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
        basis_mul, hg, map_mul, map_inv]
  · simp [rightConjugation] at ha
    simp [summand, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, basis_mul, ha]

/-- On a basis element the DPR coproduct is ΔE(g,x) = ∑_{ab=g} γ_x(a,b) E(a,x) ⊗ E(b,x). -/
def coproductBasis (i : G × G) : T := ∑ a : G, summand h n i.1 i.2 a

/-- Flux splitting respects the full DPR multiplication table on arrows. -/
theorem coproductBasis_mul (i j : G × G) :
    coproductBasis h n i * coproductBasis h n j =
      if action G i.2⁻¹ i.1 = j.1 then
        ((θ i.1 i.2 j.2 : kˣ) : k) • coproductBasis h n (i.1,i.2*j.2) else 0 := by
  obtain ⟨g,x⟩ := i
  obtain ⟨t,y⟩ := j
  change _ = if rightConjugation x g = t then _ else _
  rw [coproductBasis, coproductBasis, Finset.sum_mul]
  simp only [Finset.mul_sum, summand_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases eq : rightConjugation x g = t <;>
    simp only [eq, ite_true, ite_false, coproductBasis, Finset.smul_sum, Finset.sum_const_zero]

/-- Summing the split identity arrows gives 1 ⊗ 1. -/
theorem coproductBasis_one : ∑ g : G, coproductBasis h n (g,1) = 1 := by
  simp only [coproductBasis, summand, conjugationCochain, n.left, n.middle, n.right,
    mul_one, div_one, Units.val_one, one_smul]
  rw [Finset.sum_comm, Algebra.TensorProduct.one_def, ← sum_basis_one h n,
    TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro a _
  rw [TensorProduct.tmul_sum]
  exact Equiv.sum_comp (Equiv.mulLeft a⁻¹) (fun b => E (a,1) ⊗ₜ[k] E (b,1))

/-- The DPR coproduct is a unital algebra map D^ω(G) → D^ω(G) ⊗ D^ω(G). -/
def coproduct : D →ₐ[k] T :=
  TwistedActionAlgebra.lift (B := T) (thetaCocycle h n) (coproductBasis h n)
    (coproductBasis_one h n) (coproductBasis_mul h n)

/-- The coproduct splits the flux into all pairs with product g. -/
theorem coproduct_basis (g x : G) : coproduct h n (E (g,x)) =
    ∑ a : G, ((γ x a (a⁻¹*g) : kˣ) : k) • (E (a,x) ⊗ₜ[k] E (a⁻¹*g,x)) :=
  TwistedActionAlgebra.lift_basis (thetaCocycle h n) (coproductBasis h n)
    (coproductBasis_one h n) (coproductBasis_mul h n) (g,x)

/-- The counit on a single flux arrow is the indicator of g = 1. -/
def counitBasis (i : G × G) : k := if i.1 = 1 then 1 else 0

include n in
omit [Fintype G] in
/-- The trivial-flux indicator obeys the twisted multiplication table. -/
theorem counitBasis_mul (i j : G × G) : counitBasis (k := k) i * counitBasis j =
    if action G i.2⁻¹ i.1 = j.1 then
      ((θ i.1 i.2 j.2 : kˣ) : k) • counitBasis (i.1,i.2*j.2) else 0 := by
  obtain ⟨g,x⟩ := i
  obtain ⟨t,y⟩ := j
  change _ = if rightConjugation x g = t then _ else _
  by_cases eg : g = 1
  · subst g
    by_cases et : t = 1
    · subst t; simp [counitBasis, doubleTheta, n.left, n.right, n.middle]
    · simp [counitBasis, et, Ne.symm et]
  · simp [counitBasis, eg]

/-- The counit ε is the algebra character ε(E(g,x)) = δ_{g,1}. -/
def counit : D →ₐ[k] k :=
  TwistedActionAlgebra.lift (thetaCocycle h n) counitBasis
    (by simp [counitBasis]) (counitBasis_mul n)

/-- The counit keeps precisely the terms of degree 1. -/
theorem counit_basis (g x : G) : counit h n (E (g,x)) = if g = 1 then 1 else 0 :=
  TwistedActionAlgebra.lift_basis ..

/-- Applying ε to the first output of Δ recovers every element of D^ω(G). -/
theorem counit_left (z : D) :
    TensorProduct.lid k D ((counit h n).toLinearMap.rTensor D (coproduct h n z)) = z := by
  let L := (TensorProduct.lid k D).toLinearMap ∘ₗ
    ((counit h n).toLinearMap.rTensor D) ∘ₗ (coproduct h n).toLinearMap
  suffices e : L = LinearMap.id by exact DFunLike.congr_fun e z
  apply (basis h n).ext
  rintro ⟨g,x⟩
  change TensorProduct.lid k D ((counit h n).toLinearMap.rTensor D (coproduct h n (E (g,x)))) = _
  rw [coproduct_basis]
  simp [map_sum, counit_basis, ite_smul, conjugationCochain, n.left, n.middle]

/-- Applying ε to the second output of Δ recovers every element of D^ω(G). -/
theorem counit_right (z : D) :
    TensorProduct.rid k D ((counit h n).toLinearMap.lTensor D (coproduct h n z)) = z := by
  let L := (TensorProduct.rid k D).toLinearMap ∘ₗ
    ((counit h n).toLinearMap.lTensor D) ∘ₗ (coproduct h n).toLinearMap
  suffices e : L = LinearMap.id by exact DFunLike.congr_fun e z
  apply (basis h n).ext
  rintro ⟨g,x⟩
  change TensorProduct.rid k D ((counit h n).toLinearMap.lTensor D (coproduct h n (E (g,x)))) = _
  rw [coproduct_basis]
  simp [map_sum, counit_basis, ite_smul, inv_mul_eq_one, conjugationCochain, n.right, n.middle]

end CatLib.TwistedDouble
