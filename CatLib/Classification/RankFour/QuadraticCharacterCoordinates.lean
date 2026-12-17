/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:44:40 +08:00
-/
module

public import CatLib.Classification.RankFour.ComplementaryField

/-! # Character coordinates in the field of a simple Casimir eigenvalue -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open Polynomial IntermediateField
open scoped Classical Polynomial

/-- For a simple Casimir eigenvalue the normalized character is fixed by
every automorphism of the coefficient field fixing the eigenvalue. -/
theorem IsCharacter.mem_field_of_simple_codegree {P : Parameters} {a : Fin 4 → ℂ} (ha : P.IsCharacter a)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {x : ℂ}
    (mem : x∈K) (mass : ∑ i,a i^2=x) (simple : (tensorCasimirPolynomial P.tensor).rootMultiplicity x=1)
    (i : Fin 4) : a i∈K := by
  by_contra outside
  have inc : K≤algebraicClosure ℚ ℂ := fun y hy => mem_algebraicClosure_iff'.mpr
    ((Algebra.IsIntegral.isIntegral (R:=ℚ) (⟨y,hy⟩:K)).map K.val)
  obtain ⟨σ,fixed,moved⟩ := exists_aut_fixing_field_moving inc
    (mem_algebraicClosure_iff'.mpr ((ha.integral i).tower_top (A:=ℚ))) outside
  have hb : P.IsCharacter (σ ∘ a) := ⟨by simp [ha.1],fun j l => by simpa using congrArg σ (ha.2 j l)⟩
  have mb : ∑ j,(σ (a j))^2=x := by simpa [fixed x mem] using congrArg σ mass
  have many := two_le_multiplicity ha hb (fun eq => moved (congrFun eq i).symm) mass mb
  omega

/-- A uniquely occurring label is a simple root in either of the actual
quartic factorizations. -/
theorem simple_of_unique_label {p : ℂ[X]} (f : Fin 4 → ℝ)
    (poly : p=∏ i,(X-Polynomial.C (f i:ℂ))) {i : Fin 4} (unique : ∀ j,f j=f i → j=i) :
    p.rootMultiplicity (f i:ℂ)=1 := by
  rw [poly,←count_roots]
  have roots : (∏ j,(X-Polynomial.C (f j:ℂ))).roots=Finset.univ.val.map (fun j => (f j:ℂ)) := by
    convert roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun j => (f j:ℂ))) using 2
    simp [Finset.prod]
  rw [roots,Multiset.count_map,←Finset.filter_val]
  have singleton : (Finset.univ.filter (fun j => (f i:ℂ) = (f j:ℂ)))={i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun eq => unique j (Complex.ofReal_injective eq.symm),fun e => by rw [e]⟩
  change (Finset.univ.filter (fun j => (f i:ℂ) = (f j:ℂ))).card=1
  rw [singleton,Finset.card_singleton]

end CatLib.RankFour.Parameters
