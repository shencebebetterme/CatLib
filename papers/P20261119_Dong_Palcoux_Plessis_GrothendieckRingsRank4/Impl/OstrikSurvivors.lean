/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.DNumberTest
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchResult
public import CatLib.NumberTheory.DNumberNormQuotient

/-! # Applying the higher d-number divisibilities to the last signed factors

The first survivor has a quartic signed factor. The second has two quadratic
signed factors. All three pass Ostrik's tests for every coefficient and the
joint norm divisibilities for their respective ordinary and signed spectra.
-/
@[expose] public section
namespace Papers.Rank4

/-- A possible distinguished minimal factor must pass both sets of divisibilities. -/
def passesOstrikAndNorm (r s : Coefficients) (f : Factor) : Bool :=
  f.dNumber && dominatesNorms (f.degree,(match f with
    | .lin a => a | .quad _ b => b | .cub _ _ c => c | .quart q => q.constant).natAbs)
    (divisorKeys r ++ divisorKeys s)

set_option maxRecDepth 4096 in
/-- All higher coefficient tests hold for the exact factors which pass
the norm comparison in the two signed survivors of Proposition 12.2. -/
theorem final_signed_ostrik_checks :
    let r := coefficients finalOrdinary.casimir
    ((factorQuartic firstSigned).filter (passesOstrikAndNorm r firstSigned)) = [.quart firstSigned] ∧
    ((factorQuartic secondSigned).filter (passesOstrikAndNorm r secondSigned)) =
      [.quad (-24) 96, .quad (-72) 96] := by
  dsimp only
  rw [finalOrdinary_coefficients]
  decide +kernel

/-- The ordinary quartic and all three surviving signed factors. -/
def finalFactor (i : Fin 4) : Factor :=
  ![.quart ⟨-288,2880,-9216,9216⟩,.quart firstSigned,.quad (-24) 96,.quad (-72) 96] i

private theorem finalFactor_tests (i : Fin 4) :
    CatLib.OstrikCoefficientCriterion (finalFactor i).polynomial := by
  have passed : ∀ j, (finalFactor j).dNumber=true := by decide +kernel
  intro n _ hi
  exact ((finalFactor i).dNumber_iff_coeff_dvd.mp (passed i)) _ hi

/-- The last two signed spectra pass even the algebraic-integer quotient
test itself. Every root of any of the four factors divides every root of
any of the others. Swapping the roots gives the inverse quotient as well. -/
theorem final_factor_quotient_isIntegral (i j : Fin 4) {x y : ℂ}
    (rx : Polynomial.aeval x (finalFactor i).polynomial=0) (ry : Polynomial.aeval y (finalFactor j).polynomial=0) :
    IsIntegral ℤ (x/y) := by
  let c (k : Fin 4) : ℤ := ![9216,9216,96,96] k
  have constant (k : Fin 4) : (finalFactor k).polynomial.coeff 0 = c k := by
    fin_cases k <;> norm_num [finalFactor,Factor.polynomial,Coefficients.polynomial,firstSigned,c]
  have nz : ∀ k, c k ≠ 0 := by decide +kernel
  have degree : ∀ k, 0 < (finalFactor k).degree := by decide +kernel
  have norms : ∀ a b, (c b).natAbs^(finalFactor a).degree ∣ (c a).natAbs^(finalFactor b).degree := by decide +kernel
  apply CatLib.integral_div_of_monic_ostrik (finalFactor i).monic (finalFactor j).monic
    (by simpa using degree i) (by simpa using degree j) (by rw [constant]; exact nz i)
    (by rw [constant]; exact nz j) (finalFactor_tests i) (finalFactor_tests j) _ rx ry
  simpa only [constant,Factor.natDegree] using norms i j

end Papers.Rank4
