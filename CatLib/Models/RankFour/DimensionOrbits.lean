/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Models.RankFour.CasimirFactors
public import CatLib.NumberTheory.CodegreeNorm
public import CatLib.NumberTheory.QuarticIrreducibility
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! # Galois orbits of global dimensions on the fifteen rank-four tables

The characteristic polynomial of the Casimir on each table consists of a
principal irreducible factor and possibly rational complementary roots.
Central induction requires the quotient of the categorical dimension by the
Perron dimension to be integral. Its norm excludes the complementary roots
except for the value five on the Fibonacci product.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, Table 1 (v2).
-/
@[expose] public section
noncomputable section

namespace CatLib.RankFour.ModelDimension
open CatLib CatLib.RankFour Polynomial

private theorem principal_monic (m : Model) : (principal m).Monic := by
  cases m <;> simp only [principal,linear,quadratic] <;>
    first | exact monic_X_sub_C _ | apply monic_X_pow_add; compute_degree!

private def degree : Model → ℕ
  | .kleinFour | .cyclicFour | .repA4 | .repD10 | .tambaraYamagamiC3 => 1
  | .adjointSU2Level7 => 3
  | .adjointE8 => 4
  | _ => 2

private theorem degree_eq (m : Model) : (principal m).natDegree=degree m := by
  cases m <;> simp only [principal,degree,quadratic,linear] <;> compute_degree!

theorem principal_irreducible (m : Model) : Irreducible (principal m) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have check (m : Model) (p : ℕ) [Fact p.Prime] (deg : (principal m).natDegree ∈ Finset.Icc 1 3)
      (test : ∀ x : ZMod p, eval₂ (Int.castRingHom (ZMod p)) x (principal m) ≠ 0) :
      Irreducible (principal m) := by
    apply (principal_monic m).irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rwa [((principal_monic m).natDegree_map _)]
    · intro x; simpa only [IsRoot,eval_map] using test x
  by_cases one : degree m=1
  · exact Monic.irreducible_of_degree_eq_one (by rw [degree_eq_natDegree (principal_monic m).ne_zero,degree_eq,one]; rfl) (principal_monic _)
  by_cases four : m=.adjointE8
  · subst m
    apply irreducible_mod_prime (principal_monic _) (by rw [degree_eq];decide) 2
    · simp only [principal,eval₂_add,eval₂_neg,eval₂_sub,eval₂_C,eval₂_X,eval₂_pow,eval₂_mul]
      decide +kernel
    · intro _
      simp only [principal,coeff_add,coeff_sub,neg_mul,coeff_neg,coeff_C_mul,coeff_X_pow,coeff_X,
        coeff_C,NoQuadraticPair]
      decide +kernel
  cases m
  all_goals try contradiction
  case' fibonacciTimesC2 => apply check .fibonacciTimesC2 3
  case' adjointSU2Level6 => apply check .adjointSU2Level6 3
  case' fibonacciSquared => apply check .fibonacciSquared 2
  case' adjointSU2Level7 => apply check .adjointSU2Level7 2
  case' evenPartSPrime => apply check .evenPartSPrime 3
  case' evenPart2D2 => apply check .evenPart2D2 3
  case' haagerupH1 => apply check .haagerupH1 2
  case' nearGroupC3Three => apply check .nearGroupC3Three 2
  case' nearGroupC3Six => apply check .nearGroupC3Six 5
  all_goals first
    | rw [degree_eq]; decide +kernel
    | simp only [principal,quadratic,eval₂_add,eval₂_neg,eval₂_sub,eval₂_C,eval₂_X,eval₂_pow,eval₂_mul]
      decide +kernel

private theorem root_cases (m : Model) (z : ℂ) (h : aeval z (polynomial m)=0) :
    aeval z (principal m)=0 ∨ ∃ n∈complements m, z=(n:ℂ) := by
  rw [polynomial,map_mul,map_pow,mul_eq_zero] at h
  rcases h with hp|h
  · exact Or.inl (eq_zero_of_pow_eq_zero hp)
  right
  generalize complements m=L at h ⊢
  induction L with
  | nil => simp at h
  | cons n l ih =>
    simp only [List.map_cons,List.prod_cons,map_mul,mul_eq_zero] at h
    rcases h with root|root
    · exact ⟨n,List.mem_cons_self,sub_eq_zero.mp (by simpa [linear] using root)⟩
    · obtain ⟨b,hb,eq⟩ := ih root
      exact ⟨b,List.mem_cons_of_mem _ hb,eq⟩

/-- The roots of the principal factor form a single orbit under automorphisms
of the complex field. -/
theorem principal_conjugate (m : Model) {z w : ℂ}
    (hz : aeval z (principal m)=0) (hw : aeval w (principal m)=0) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ z=w := by
  have mon := principal_monic m
  have int : IsIntegral ℤ z := ⟨_,mon,hz⟩
  have minq : (principal m).map (algebraMap ℤ ℚ)=minpoly ℚ z :=
    minpoly.eq_of_irreducible_of_monic
      (mon.irreducible_iff_irreducible_map_fraction_map.mp (principal_irreducible m))
      (by rwa [aeval_map_algebraMap]) (mon.map _)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int] at minq
  have min : principal m=minpoly ℤ z :=
    Polynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α:=ℚ)) minq
  exact exists_complex_lift_of_minpoly_root int (min ▸ hw)

/-- The principal orbit has the full degree of the corresponding
irreducible factor. -/
theorem card_principal_roots (m : Model) :
    Nat.card {z : ℂ // aeval z (principal m) = 0} = (principal m).natDegree := by
  let p := (principal m).map (algebraMap ℤ ℚ)
  have irr : Irreducible p :=
    (principal_monic m).irreducible_iff_irreducible_map_fraction_map.mp
      (principal_irreducible m)
  let e : {z : ℂ // aeval z (principal m) = 0} ≃ p.rootSet ℂ :=
    Equiv.subtypeEquivRight fun z => by
      rw [mem_rootSet_of_ne irr.ne_zero]
      exact (congrArg (· = 0) (aeval_map_algebraMap ℚ z (principal m))).symm.to_iff
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree irr.separable (IsAlgClosed.splits _)]
  exact (principal_monic m).natDegree_map _

theorem card_adjointE8_roots :
    Nat.card {z : ℂ // aeval z (principal .adjointE8) = 0} = 4 :=
  (card_principal_roots _).trans (degree_eq _)

/-- The absolute norm of a root in the principal orbit. -/
private def norm : Model → ℕ
  | .kleinFour | .cyclicFour => 4
  | .fibonacciTimesC2 => 20
  | .repD10 => 10
  | .adjointSU2Level6 | .evenPartSPrime => 32
  | .fibonacciSquared => 25
  | .adjointSU2Level7 => 243
  | .tambaraYamagamiC3 => 6
  | .evenPart2D2 => 80
  | .haagerupH1 => 117
  | .repA4 => 12
  | .adjointE8 => 1125
  | .nearGroupC3Three => 63
  | .nearGroupC3Six => 144

private theorem principal_norm (m : Model) : ((principal m).coeff 0).natAbs=norm m := by
  cases m <;> norm_num [coeff_zero_eq_eval_zero,principal,linear,quadratic,norm]

private theorem integral_complement (m : Model) {D : ℂ} (hD : aeval D (principal m)=0)
    (n : ℕ) (h : IsIntegral ℤ ((n:ℂ)/D)) : norm m∣n^(degree m) := by
  have positive : 0<norm m := by cases m <;> decide
  have nz : (principal m).coeff 0≠0 := by intro e; rw [←principal_norm,e] at positive; exact (by decide : ¬0<(0:ℕ)) positive
  have dvd := codegree_norm_dvd_of_integral_ratios (monic_X_sub_C (n:ℤ)) (principal_monic m) nz
    (fun x hx y hy => by
      obtain ⟨σ,eq⟩ := principal_conjugate m hD hy
      have xn : x=(n:ℂ) := sub_eq_zero.mp (by simpa using hx)
      simpa [xn,eq] using h.map (σ.toAlgHom.restrictScalars ℤ))
  rw [principal_norm,degree_eq,natDegree_X_sub_C,pow_one] at dvd
  simpa [coeff_zero_eq_eval_zero] using dvd

private theorem norm_check : ∀ m : Model, (complements m).all (fun n =>
    decide (norm m∣n^(degree m) → m=.fibonacciSquared ∧ n=5))=true := by decide +kernel

/-- Every possible categorical global dimension belongs to the Perron
Galois orbit, except for dimension five on the Fibonacci product. The
hypotheses identify the Perron root among the factors and express central
induction integrality. -/
theorem dichotomy (m : Model) {E : ℂ} {D : ℝ}
    (hE : aeval E (polynomial m)=0) (hD : aeval (D:ℂ) (polynomial m)=0)
    (sep : (complementMax m:ℝ)<D) (quot : IsIntegral ℤ (E/(D:ℂ))) :
    (∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ E=(D:ℂ)) ∨
      (m=.fibonacciSquared ∧ E=5 ∧ D=(15+5*Real.sqrt 5)/2) := by
  have principalD : aeval (D:ℂ) (principal m)=0 := by
    rcases root_cases m _ hD with h|⟨n,mem,e⟩
    · exact h
    have bound : ∀ m : Model,(complements m).all (fun n => decide (n ≤ complementMax m))=true := by decide +kernel
    have le : n≤complementMax m := of_decide_eq_true (List.all_eq_true.mp (bound m) n mem)
    have de : D=(n:ℝ) := by exact_mod_cast e
    exact (sep.not_ge (de ▸ (by exact_mod_cast le))).elim
  rcases root_cases m _ hE with h|⟨n,mem,e⟩
  · exact Or.inl (principal_conjugate m h principalD)
  have ok := of_decide_eq_true (List.all_eq_true.mp (norm_check m) n mem)
  obtain ⟨rfl,rfl⟩ := ok (integral_complement m principalD n (e ▸ quot))
  refine Or.inr ⟨rfl,by simpa using e,?_⟩
  have root : D^2-15*D+25=0 := by
    have eq : (D:ℂ)^2-15*(D:ℂ)+25=0 := by
      simp only [principal,quadratic,map_add,map_mul,map_neg,map_pow,aeval_X,aeval_C] at principalD
      norm_num only [map_ofNat] at principalD
      linear_combination principalD
    exact_mod_cast eq
  have low : 5<D := sep
  have sq : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have sort : (15-5*Real.sqrt 5)/2<5 := by nlinarith only [sq,Real.sqrt_nonneg 5]
  have roots : (D-(15-5*Real.sqrt 5)/2)*(D-(15+5*Real.sqrt 5)/2)=0 := by
    linear_combination root-25/4*sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp roots).resolve_left (sub_ne_zero.mpr (sort.trans low).ne'))

end CatLib.RankFour.ModelDimension
