/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticOrderMoments
public import CatLib.Classification.RankFour.QuarticProfileCorrectness
public import CatLib.NumberTheory.SmallRealConductors

/-! # The quartic conductor obstruction, §3.5 of the revised paper

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization QuarticProfiles
open CatLib.RankFour.QuarticBounds.Outside CatLib.RankFour.QuarticDescent
open scoped IntermediateField Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) {v w : ℝ}

local notation "E" => signedSquaredDimension sd
local notation "D" => fusionGlobalFPDim (C:=C) ℂ
local notation "Orbit" => QuarticReciprocalOrbit D E (signedDimensionField sd) v w

private theorem reindex_vandermonde (α : Fin 4 → ℝ) (π : Equiv.Perm (Fin 4)) :
    (Matrix.vandermonde (α ∘ π)).det^2=(Matrix.vandermonde α).det^2 := by
  have eq : Matrix.vandermonde (α ∘ π)=(Matrix.vandermonde α).submatrix π (Equiv.refl _) := rfl
  rw [eq,←sq_abs,Matrix.abs_det_submatrix_equiv_equiv,sq_abs]

include e in
/-- For the reciprocal orbit supplied by central induction, the weights of
a primitive quartic ratio cannot satisfy the three signed conductor pair bounds.
All polynomial, index, moment, and integrality conditions are derived here. -/
theorem quartic_conductor_obstruction (A : Orbit) (degree : Module.finrank ℚ ℚ⟮(D:ℂ)⟯=4)
    (primitive : Function.Injective A.α)
    (pairs : ∀ j : Fin 3, (2*(A.q 0+A.q j.succ)-1)^2≤1/2) : False := by
  obtain ⟨π,π0,⟨z,pair⟩,_⟩ := integral_pair_discriminants A.ρ A.transitive A.comm
    (fun i => (A.α i:ℂ)) A.integral A.conjugates
  let x := A.α ∘ π
  let q := A.q ∘ π
  have x0 : x 0=A.α 0 := by simp [x,π0]
  have q0 : q 0=A.q 0 := by simp [q,π0]
  have inj : Function.Injective x := primitive.comp π.injective
  have pos (i) : 0<A.α i := by
    have h := A.pp i; rw [A.ratio] at h
    exact pos_of_mul_pos_left h (A.qp i).le
  have small : A.α 0<1 := by
    have h := A.strict
    rw [A.ratio] at h
    exact lt_of_mul_lt_mul_right (h.trans_eq (one_mul (A.q 0)).symm) (A.qp 0).le
  have first : ∑ i,A.q i*A.α i=1 := by simpa only [A.ratio,mul_comm] using A.sump
  have norm : ∏ i,x i=(A.h:ℝ)^2 := (Equiv.prod_comp π A.α).trans A.norm
  have mass : ∑ i,q i=1 := (Equiv.sum_comp π A.q).trans A.sumq
  have first' : ∑ i,q i*x i=1 := (Equiv.sum_comp π (fun i => A.q i*A.α i)).trans first
  obtain ⟨P,cr⟩ := exists_orbit_coefficients A.ρ (fun i => (A.α i:ℂ)) A.integral A.conjugates π
  have roots : P.roots (x 0) (x 1) (x 2) (x 3) := CatLib.RankFour.QuarticBounds.Outside.Coefficients.realRoots (P:=P) cr
  have traceX : (P.t:ℝ)=∑ i,A.α i := by rw [←Equiv.sum_comp π A.α,Fin.sum_univ_four]; exact roots.1
  have traceBound := trace_lt_fourteen A.α A.q pos A.qp small.le (A.least 1) A.second A.sumq first (pairs 0)
  have norm' : x 0*x 1*x 2*x 3=(A.h:ℝ)^2 := by simpa only [Fin.prod_univ_four,mul_assoc] using norm
  have hu := trace_sq_gt_sixteen _ _ _ _ (A.h:ℝ) (pos _) (pos _) (pos _) (pos _)
    (Nat.cast_nonneg _) (inj.ne (by decide : (0:Fin 4)≠1)) norm'
  change 16*(A.h:ℝ)<(x 0+x 1+x 2+x 3)^2 at hu
  rw [←roots.1] at hu
  have ub : 16*(A.h:ℤ)<P.t^2 := by exact_mod_cast hu
  have trpos : 0<(P.t:ℝ) := by rw [traceX]; exact Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty
  have trace : 5≤P.t ∧ P.t≤13 := by
    rw [←traceX] at traceBound
    have th : P.t<14 := by exact_mod_cast traceBound
    have one : (1:ℝ)≤A.h := by exact_mod_cast A.hp
    have lt : (4:ℝ)<P.t := by nlinarith only [hu,one,trpos]
    exact ⟨by exact_mod_cast lt,by omega⟩
  have H : P.h=(A.h:ℤ)^2 := by exact_mod_cast roots.2.2.2.trans norm'
  have nz : P.h≠0 := by rw [H]; positivity [A.hp]
  have div := P.divisibilities nz _ cr (fun i j => A.quotient (π i) (π j))
  have irr := irreducible_of_transitive_roots P (fun i => (x i:ℂ)) cr
    (Complex.ofReal_injective.comp inj) (A.integral (π 0)) (fun i => by
      obtain ⟨σ,hσ⟩ := A.transitive (π 0) (π i)
      exact ⟨σ,(A.conjugates σ _).trans (by rw [hσ];rfl)⟩)
  have hp := mem_polynomials P x roots (fun i => pos (π i)) inj (x0.trans_lt small) irr trace
    (A.h:ℤ) (by exact_mod_cast A.hp) H ub.le div z (by exact_mod_cast pair)
  obtain ⟨m₂,m₂v⟩ := A.moment_integer sd e 2
  obtain ⟨m₃,m₃v⟩ := A.moment_integer sd e 3
  have sec : ∑ i,q i*x i^2=(m₂:ℝ) := (Equiv.sum_comp π _).trans m₂v
  have third : ∑ i,q i*x i^3=(m₃:ℝ) := (Equiv.sum_comp π _).trans m₃v
  obtain ⟨disc,index⟩ := determinants P x q roots m₂ m₃ mass first' sec third
  have positive_det : 0<(Matrix.vandermonde x).det^2 := sq_pos_of_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  have posR : 0<det4 (weighted P m₂ m₃) := by
    exact_mod_cast index.trans_gt (mul_pos positive_det (Finset.prod_pos fun i _ => A.qp (π i)))
  obtain ⟨r,ratSq⟩ := A.rational_index_square sd e degree
  have index' := index
  rw [reindex_vandermonde] at index'
  have qprod : (∏ i,q i)=∏ i,A.q i := Equiv.prod_comp π A.q
  rw [qprod] at index'
  have sqR : IsSquare (det4 (weighted P m₂ m₃)) := by
    have eqR : ((det4 (weighted P m₂ m₃):ℤ):ℂ)=(r:ℂ)^2 := by
      simpa only [Complex.ofReal_intCast] using (congrArg Complex.ofReal index').trans ratSq
    obtain ⟨k,hk⟩ := integral_rational_square r eqR (isIntegral_intCast _)
    have h : det4 (weighted P m₂ m₃)=k^2 := by exact_mod_cast hk
    exact ⟨k,by simpa only [pow_two] using h⟩
  obtain ⟨n,hn⟩ := A.ordinary_norm_integer sd
  have pr : (∏ i,A.p i)=(P.h:ℝ)*(∏ i,q i) := by
    have prodα : (∏ i,A.α i)=(P.h:ℝ) := by rw [←Equiv.prod_comp π A.α]; exact norm.trans (by exact_mod_cast H.symm)
    simp_rw [A.ratio]; rw [Finset.prod_mul_distrib,prodα,qprod]
  rw [pr] at hn
  have dvd : det4 (weighted P m₂ m₃)*P.h ∣ det4 (ordinary P) := by
    refine ⟨n,?_⟩
    apply Int.cast_injective (α:=ℝ)
    push_cast
    rw [disc,index]
    linarith only [congrArg (fun y : ℝ => (Matrix.vandermonde x).det^2*y) hn]
  have test : normTest P m₂ m₃=true := by
    unfold normTest
    rw [indexDet_eq]
    exact decide_eq_true ⟨posR,dvd,sqR⟩
  have hm := mem_momentPairs P m₂ m₃ (moment_ranges P x q roots (fun i => pos _) (fun i => A.qp _)
    (x0.trans_lt small) mass first' m₂ m₃ sec third) test
  have lower := (lower_bound_of_profile P x q roots inj (fun i => x0.trans_le (A.ratio_least sd (π i)))
    (fun i => q0.trans_le (A.least (π i))) (fun i => A.qp _) mass first' m₂ m₃ sec third hp hm).2
  have upper := trace_sq_le_of_pairs A.q A.sumq pairs
  have qsum := Equiv.sum_comp π (fun i => (A.q i)^2)
  change (∑ i,(q i)^2)=_ at qsum
  linarith only [lower,upper,qsum]

include e in
/-- The signed Fourier coefficient estimate (3.8) excludes the primitive
quartic orbit for either identification of its Galois group. The numbering
of the nonidentity embeddings is arbitrary. -/
theorem quartic_fourier_obstruction (A : Orbit) (degree : Module.finrank ℚ ℚ⟮(D:ℂ)⟯=4)
    (primitive : Function.Injective A.α) (π : Equiv.Perm (Fin 4)) (unit : π 0=0)
    (cyclic : Bool) (c : Fin 3 → ℕ) (lo : ∀ j,5≤c j)
    (large : cyclic=true → ∀ j : Fin 3,j≠0 → 15≤c j)
    (estimate : ∀ j,fourierSquares cyclic (A.q ∘ π) j≤((c j).gcd 4:ℝ)/(c j)) : False := by
  have b := pairs_of_conductor_estimates cyclic (A.q ∘ π) ((Equiv.sum_comp π A.q).trans A.sumq)
    c lo large estimate
  apply quartic_conductor_obstruction sd e A degree primitive
  intro j
  obtain ⟨k,hk⟩ := π.surjective j.succ
  have nz : k≠0 := fun z => j.succ_ne_zero ((hk.symm.trans (congrArg π z)).trans unit)
  obtain ⟨l,hl⟩ := Fin.exists_succ_eq.mpr nz
  simpa only [Function.comp_apply,unit,hl,hk] using b l

include e in
/-- In the Dirichlet-character formulation of Lemma 3.6 the lower bounds
on the conductors follow from evenness and the orders of the characters. -/
theorem quartic_dirichlet_obstruction (A : Orbit) (degree : Module.finrank ℚ ℚ⟮(D:ℂ)⟯=4)
    (primitive : Function.Injective A.α) (π : Equiv.Perm (Fin 4)) (unit : π 0=0)
    (cyclic : Bool) {N : ℕ} [NeZero N] (χ : Fin 3 → DirichletCharacter ℂ N)
    (even : ∀ j,(χ j).Even) (nontrivial : ∀ j, ∃ u,(χ j).toUnitHom u≠1)
    (orders : cyclic=true → ∀ j : Fin 3,j≠0 →
      (∀ u,((χ j).toUnitHom u)^4=1) ∧ ∃ u,((χ j).toUnitHom u)^2≠1)
    (estimate : ∀ j,fourierSquares cyclic (A.q ∘ π) j≤((χ j).conductor.gcd 4:ℝ)/(χ j).conductor) :
    False := by
  apply quartic_fourier_obstruction sd e A degree primitive π unit cyclic (fun j => (χ j).conductor)
    (fun j => five_le_even_conductor _ (even j) (nontrivial j)) _ estimate
  intro hc j hj
  obtain ⟨order,four⟩ := orders hc j hj
  exact fifteen_le_even_quartic_conductor _ (even j) order four

end CatLib.RankFour
