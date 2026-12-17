/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CensusEntry
public import CatLib.Classification.RankFour.CasimirRootMoments
public import CatLib.Models.RankFour.Membership

/-! # The Fibonacci product at the endpoint of quadratic descent

In §3.4 of Dong–Palcoux–Plessis v2 the last profile has ordinary
dimension satisfying D²−15D+25=0. Comparing the ordinary fusion
tables below 14 identifies its ring. Multiplicity-free signed
descent then constructs a spherical structure.
-/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization Polynomial

/-- The resultant of the quartic q with X²−15X+25, evaluated after
reducing q to uX+v modulo the quadratic. -/
private def fibonacciResultant (q : Coefficients) : ℤ :=
  let u := 2625+200*q.cubic+15*q.quadratic+q.linear
  let v := -5000-375*q.cubic-25*q.quadratic+q.constant
  v^2+15*u*v+25*u^2

private theorem fibonacciResultant_zero (q : Coefficients) {x : ℂ}
    (dim : x^2-15*x+25=0)
    (root : (q.polynomial.map (Int.castRingHom ℂ)).eval x=0) : fibonacciResultant q=0 := by
  simp only [Coefficients.polynomial,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_mul,Polynomial.map_C,eval_add,eval_mul,eval_pow,eval_X,eval_C,
    Int.coe_castRingHom] at root
  let u : ℤ := 2625+200*q.cubic+15*q.quadratic+q.linear
  let v : ℤ := -5000-375*q.cubic-25*q.quadratic+q.constant
  have linear : (u:ℂ)*x+v=0 := by
    dsimp [u,v]; push_cast
    linear_combination root - (x^2+(q.cubic+15)*x+(q.quadratic+15*q.cubic+200))*dim
  have res : (v:ℂ)^2+15*u*v+25*(u:ℂ)^2=0 := by
    linear_combination ((v:ℂ)+15*u-u*x)*linear+(u:ℂ)^2*dim
  exact_mod_cast res

private def fibonacciOrdinary : Parameters := ⟨1,0,0,0,1,1,1,0,1,1⟩

set_option maxHeartbeats 0 in
private theorem fibonacci_ordinary_census :
    (ordinaryCensus 3 14).all (fun p => decide (fibonacciResultant (coefficients p.casimir)=0 →
       p=fibonacciOrdinary))=true := by decide +kernel

/-- A self-dual rank-four category in the final ordinary dimension profile
has the Fibonacci product ring and admits a spherical structure. -/
theorem fibonacci_product_of_quadratic_profile {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (rank : Fintype.card (SimpleClass C)=4)
    (profile : (fusionGlobalFPDim (C:=C) ℂ)^2-15*fusionGlobalFPDim (C:=C) ℂ+25=0) :
    Model.fibonacciSquared.Represents C ∧ AdmitsSphericalStructure C := by
  let D := fusionGlobalFPDim (C:=C) ℂ
  have cut : D<14 := by
    change D^2-15*D+25=0 at profile
    by_contra! bad
    nlinarith only [profile,mul_nonneg (show 0≤D-14 by linarith) (show 0≤D-1 by linarith)]
  obtain ⟨base,unit,_⟩ := category_number_duality ℂ rank
  obtain ⟨e,hu,member⟩ := exists_mem_ordinaryCensus_of_cutoff 3 14 (by norm_num) sd base unit (by simpa using cut)
  let P := Parameters.read (ordinaryTensor e)
  have root := ordinary_conjugate_casimir_root sd e hu (RingEquiv.refl ℂ)
  rw [←read_ordinaryTensor sd e hu,tensorCasimirPolynomial_parameters,←coefficients_polynomial] at root
  have zero := fibonacciResultant_zero (coefficients P.casimir) (x:=(D:ℂ)) (by exact_mod_cast profile) root
  have found := (of_decide_eq_true (List.all_eq_true.mp fibonacci_ordinary_census _ member)) zero
  have T := read_ordinaryTensor sd e hu
  rw [found] at T
  have table : categoryTable ℂ e=Model.fibonacciSquared.table := by
    funext i j k
    have eq := congrFun (congrFun (congrFun T i) j) k
    have exactModel : ∀ i j k, fibonacciOrdinary.tensor i j k=(Model.fibonacciSquared.table i j k:ℤ) := by decide +kernel
    rw [exactModel] at eq
    change (Model.fibonacciSquared.table i j k : ℤ)=(categoryTable ℂ e i j k : ℤ) at eq
    exact_mod_cast eq.symm
  exact ⟨(Model.fibonacciSquared.represents_iff e).mpr (table ▸ ⟨Equiv.refl _,fun _ _ _ => rfl⟩),
    Model.spherical_of_selfDualMultiplicityOne .fibonacciSquared (by decide) e
      (by rw [table]; exact ⟨Equiv.refl _,fun _ _ _ => rfl⟩)⟩

end Papers.Rank4
