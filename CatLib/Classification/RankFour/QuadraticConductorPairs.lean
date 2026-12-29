/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticIntegerCoordinates
public import CatLib.Classification.RankFour.QuadraticProfileDescent

/-! # Arithmetical consequences of the quadratic field of character values

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.QuadraticConductor
open CatLib CatLib.RankFour IntermediateField
variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {τ : ℂ ≃+* ℂ}
  (pair : ∀ x : K,((Algebra.trace ℚ K x:ℚ):ℂ)=(x:ℂ)+τ x ∧
    ((Algebra.norm ℚ x:ℚ):ℂ)=(x:ℂ)*τ x)

include pair

export CatLib.QuadraticCharacter
  (trace_dvd_of_conjugate_rows positive_pair complementary_unit column_conjugates)

/-- The Perron column, together with the strict reciprocal-mass comparison,
supplies the least-unit exclusion and its complete Pell data. -/
theorem perron_column_unit {m : ℕ} (sf : Squarefree m) (large : 1<m)
    (rm : (Real.sqrt m:ℂ)∈K) (anti : τ (Real.sqrt m:ℂ)= -(Real.sqrt m:ℂ))
    {x y ξ ξ' : ℝ} (xm : (x:ℂ)∈K) (dn : IsDNumber (x:ℂ)) (conj : τ (x:ℂ)=(y:ℂ))
    (yp : 0<y) (order : y<x) (ip : IsIntegral ℤ (ξ:ℂ))
    (hp : 0<ξ) (hp' : 0<ξ') (tr : ∃ t : ℚ,(t:ℝ)=ξ+ξ')
    (weight : ∃ s : ℚ,(s:ℝ)=ξ/x+ξ'/y) (lt : ξ/x+ξ'/y<1/x+1/y) :
    ∃ U V : ℕ, (U:ℝ)=x/y+y/x ∧ 3≤U ∧ 0<V ∧ U^2=4+fundamentalDiscriminant m*V^2 ∧
      ShortFunctional (fundamentalDiscriminant m) U V := by
  obtain ⟨U,V,ut,t3,vp,pell,uc⟩ := complementary_unit pair sf large rm anti xm dn conj yp order
  have xp := yp.trans order
  obtain ⟨zm,zc⟩ := column_conjugates pair xm order.ne' xp yp conj tr weight
  have z := integerCoordinates pair sf large rm anti zm ip
  rw [zc] at z
  obtain ⟨z⟩ := z
  have a : (z.trace:ℝ)=ξ+ξ' := by exact_mod_cast z.sum
  have b : ξ-ξ'=(z.coeff:ℝ)*Real.sqrt (fundamentalDiscriminant m) := by exact_mod_cast z.difference
  refine ⟨U,V,ut,t3,vp,pell,shortFunctional_of_trace z.parity pell (x/y) ξ ξ' uc ?_ ?_ ?_ ?_⟩
  · linarith only [a,b]
  · linarith only [a,b]
  · positivity
  · have eq : (ξ+(x/y)*ξ')/(1+x/y)=(ξ/x+ξ'/y)/(1/x+1/y) := by
      field_simp [xp.ne',yp.ne']
    rw [eq]
    exact (div_lt_one (by positivity)).mpr lt

end CatLib.RankFour.QuadraticConductor
