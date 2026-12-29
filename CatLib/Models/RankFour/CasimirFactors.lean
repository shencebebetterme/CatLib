/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import Mathlib.Algebra.Polynomial.Basic

/-! # The principal and complementary Casimir factors on Table 1

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, Table 1 (v2).
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.ModelDimension
open CatLib CatLib.RankFour Polynomial

def linear (n : ℕ) : ℤ[X] := X-C (n:ℤ)
def quadratic (a b : ℤ) : ℤ[X] := X^2+(-C a*X+C b)

/-- The irreducible integer polynomial of the Perron codegree. -/
def principal : Model → ℤ[X]
  | .kleinFour | .cyclicFour => linear 4
  | .fibonacciTimesC2 => quadratic 10 20
  | .repD10 => linear 10
  | .adjointSU2Level6 | .evenPartSPrime => quadratic 16 32
  | .fibonacciSquared => quadratic 15 25
  | .adjointSU2Level7 => X^3+(-C 27*X^2+C 162*X-C 243)
  | .tambaraYamagamiC3 => linear 6
  | .evenPart2D2 => quadratic 40 80
  | .haagerupH1 => quadratic 39 117
  | .repA4 => linear 12
  | .adjointE8 => X^4+(-C 45*X^3+C 375*X^2-C 1125*X+C 1125)
  | .nearGroupC3Three => quadratic 21 63
  | .nearGroupC3Six => quadratic 48 144

def multiplicity : Model → ℕ
  | .kleinFour | .cyclicFour => 4
  | .fibonacciTimesC2 | .tambaraYamagamiC3 => 2
  | _ => 1

def complements : Model → List ℕ
  | .repD10 => [5,5,2]
  | .adjointSU2Level6 | .evenPartSPrime | .evenPart2D2 => [4,4]
  | .fibonacciSquared => [5,5]
  | .adjointSU2Level7 => [3]
  | .tambaraYamagamiC3 | .nearGroupC3Three | .nearGroupC3Six | .haagerupH1 => [3,3]
  | .repA4 => [4,3,3]
  | _ => []

def complementMax (m : Model) : ℕ := (complements m).foldr max 0

/-- The complete factorization of the Table 1 Casimir polynomials. -/
def polynomial (m : Model) : ℤ[X] :=
  (principal m)^(multiplicity m)*((complements m).map linear).prod

end CatLib.RankFour.ModelDimension
