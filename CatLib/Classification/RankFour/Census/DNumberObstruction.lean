/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:18:51 +08:00
-/
module

public import CatLib.Classification.RankFour.CasimirDNumbers
public import CatLib.Classification.RankFour.Census.Perron
public import CatLib.NumberTheory.QuarticIrreducibility
public import CatLib.Classification.RankFour.Census.PolynomialProperties
import Mathlib.Tactic.ComputeDegree

/-! # Ten d-number obstructions for rank-four fusion rules

The last six spurious primitive tables and the four spurious pairs
with a fixed involution each have a monic Casimir factor whose norm
does not divide the appropriate power of its trace. We certify
irreducibility over prime fields of order at most five.
-/

@[expose] public section
namespace CatLib.RankFour.Census
open CategoryTheory SelfDualSphericalization Polynomial

/-- The ten polynomials, as descending coefficient vectors. -/
def forbidden : List Coefficients :=
  [⟨-30,240,-725,725⟩, ⟨-70,636,-1957,1957⟩, ⟨-85,740,-2225,2225⟩, ⟨-190,1700,-5125,5125⟩,
   ⟨-90,775,-2313,2313⟩, ⟨-201,1836,-5589,5589⟩, ⟨-33,291,-916,916⟩, ⟨-45,402,-1264,1264⟩,
   ⟨-40,348,-1088,1088⟩, ⟨-49,486,-1568,1568⟩]

private def Obstructed (q : Coefficients) : Prop :=
  ∃ g : ℤ[X], g.Monic ∧ Irreducible g ∧ g ∣ q.polynomial ∧ ¬ OstrikCoefficientCriterion g

private theorem badQuartic (a b c d : ℤ) (p : ℕ) [Fact p.Prime]
    (root : ∀ x : ZMod p, x^4 + a*x^3 + b*x^2 + c*x + d ≠ 0)
    (pairs : NoQuadraticPair (K := ZMod p) a b c d) (bad : ¬ d ∣ a^4) :
    Obstructed ⟨a,b,c,d⟩ := by
  let q : Coefficients := ⟨a,b,c,d⟩
  refine ⟨q.polynomial,q.monic,irreducible_mod_prime q.monic (by rw [q.natDegree];decide)
    p ?_ ?_,dvd_rfl,?_⟩
  · intro x
    simpa only [q,Coefficients.polynomial,eval₂_add,eval₂_C,eval₂_X,eval₂_pow,eval₂_mul] using! root x
  · intro _
    simp only [q,Coefficients.polynomial,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X]
    simpa using pairs
  · intro h
    have div := h 1 le_rfl (by rw [q.natDegree];decide)
    rw [q.natDegree] at div
    simp only [q,Coefficients.polynomial,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X] at div
    apply bad
    simpa using div

private theorem badCubic (a b c u : ℤ) (p : ℕ) [Fact p.Prime]
    (root : ∀ x : ZMod p, x^3 + a*x^2 + b*x + c ≠ 0)
    (bad : ¬ c ∣ a^3) :
    Obstructed ⟨a+u,b+a*u,c+b*u,c*u⟩ := by
  let g : ℤ[X] := X^3 + (C a * X^2 + C b * X + C c)
  have mon : g.Monic := by unfold g; apply monic_X_pow_add; compute_degree!
  have deg : g.natDegree = 3 := by unfold g; compute_degree!
  refine ⟨g,mon,irreducible_mod_prime mon (by rw [deg];decide) p ?_
    (by rw [deg];norm_num),⟨X + C u,?_⟩,?_⟩
  · intro x
    simpa only [g,eval₂_add,eval₂_C,eval₂_X,eval₂_pow,eval₂_mul,← add_assoc] using! root x
  · simp only [Coefficients.polynomial,g,C_add,C_mul]
    ring
  · intro h
    have div := h 1 le_rfl (by rw [deg];decide)
    rw [deg] at div
    simp only [g,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X] at div
    apply bad
    simpa using div

private theorem badQuadratic (a b u v : ℤ) (p : ℕ) [Fact p.Prime]
    (root : ∀ x : ZMod p, x^2 + a*x + b ≠ 0)
    (bad : ¬ b ∣ a^2) :
    Obstructed ⟨a+u,b+a*u+v,b*u+a*v,b*v⟩ := by
  let g : ℤ[X] := X^2 + (C a * X + C b)
  have mon : g.Monic := by unfold g; apply monic_X_pow_add; compute_degree!
  have deg : g.natDegree = 2 := by unfold g; compute_degree!
  refine ⟨g,mon,irreducible_mod_prime mon (by rw [deg];decide) p ?_
    (by rw [deg];norm_num),⟨X^2 + C u*X + C v,?_⟩,?_⟩
  · intro x
    simpa only [g,eval₂_add,eval₂_C,eval₂_X,eval₂_pow,eval₂_mul,← add_assoc] using! root x
  · simp only [Coefficients.polynomial,g,C_add,C_mul]
    ring
  · intro h
    have div := h 1 le_rfl (by rw [deg];decide)
    rw [deg] at div
    simp only [g,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X] at div
    apply bad
    simpa using div

set_option maxHeartbeats 550000 in
private theorem obstruction {q : Coefficients} (mem : q ∈ forbidden) : Obstructed q := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply badQuartic _ _ _ _ 2 <;> first | decide +kernel | unfold NoQuadraticPair; decide +kernel
  · apply badQuartic _ _ _ _ 2 <;> first | decide +kernel | unfold NoQuadraticPair; decide +kernel
  · apply badQuartic _ _ _ _ 3 <;> first | decide +kernel | unfold NoQuadraticPair; decide +kernel
  · apply badQuartic _ _ _ _ 2 <;> first | decide +kernel | unfold NoQuadraticPair; decide +kernel
  · exact badCubic (-87) 514 (-771) (-3) 2 (by decide +kernel) (by decide +kernel)
  · exact badCubic (-198) 1242 (-1863) (-3) 5 (by decide +kernel) (by decide +kernel)
  · exact badCubic (-31) 229 (-458) (-2) 3 (by decide +kernel) (by decide +kernel)
  · exact badCubic (-43) 316 (-632) (-2) 3 (by decide +kernel) (by decide +kernel)
  · exact badQuadratic (-34) 136 (-6) 8 5 (by decide +kernel) (by decide +kernel)
  · exact badQuadratic (-40) 112 (-9) 14 5 (by decide +kernel) (by decide +kernel)

/-- No actual self-dual fusion table of rank four has one of the
ten forbidden characteristic polynomials. -/
theorem avoids_forbidden {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) :
    coefficients (gramEntries (Parameters.read (ordinaryTensor e))) ∉ forbidden := by
  intro mem
  obtain ⟨g,mon,irr,⟨r,hr⟩,bad⟩ := obstruction mem
  rw [gramEntries_eq,coefficients_polynomial] at hr
  apply bad
  apply casimir_irreducible_ostrik sd e hu g mon irr
  apply dvd_mul_of_dvd_left
  conv_rhs => rw [← read_ordinaryTensor sd e hu,tensorCasimirPolynomial_parameters,hr,
    Polynomial.map_mul]
  exact dvd_mul_right _ _

end CatLib.RankFour.Census
