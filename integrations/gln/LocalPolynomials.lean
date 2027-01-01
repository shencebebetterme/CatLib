/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:10:50 +08:00
-/
import integrations.gln.LocalOperators

/-! # Local determinant corrections in the duality formula -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands
open HE ProductFormulaTraceTheory InertiaGroupOfValuation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {Λ : Type} [Ring Λ] [Algebra (PadicAlgClosureIntegers₅ l) Λ]

open Polynomial LogarithmicDerivative KroneckerEigenvalues

theorem psm_identity {d : ℕ} (B C : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l))
    (Y Z : Multiset (PadicAlgClosure₃ l))
    (h : ∀ k : ℕ, 1 ≤ k → (B^k).trace - (C^k).trace = psm Y k - psm Z k) :
    B.charpolyRev * pp Z = C.charpolyRev * pp Y := by
  have ld (M : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)) :
      IsNegLogDerivative M.charpolyRev (sr 1 fun j => (M ^ j).trace) := by
    simpa using isNegLogDerivative_expand_charpolyRev 1 le_rfl M
  ext i
  rw [← sub_eq_zero, ← Polynomial.coeff_sub]
  refine (Polynomial.X_pow_dvd_iff.mp
    (((ld B).mul (ld_pp_sr_psm Z)).uq ((ld C).mul (ld_pp_sr_psm Y)) (i+1) ?_)) i (Nat.lt_succ_self i)
  intro j _ hj
  simp only [map_add,sr,PowerSeries.coeff_mk,show j ≠ 0 by omega,ne_eq,not_false_iff,
    and_true,one_dvd,ite_true,Nat.cast_one,one_mul,Nat.div_one]
  linear_combination h j hj

def InertiaUnit {H : Subgroup (GK K)} (s : ClosureValuationSubring K) (π : H →* Λ) : Prop :=
  ∃ g : H, InertAt g.1 s ∧ IsUnit (1 - π g)

structure LocalPair (l p : ℕ) [Fact l.Prime] {H : Subgroup (GK K)}
    (s : ClosureValuationSubring K) {Λ : Type} [Ring Λ] [Algebra (PadicAlgClosureIntegers₅ l) Λ]
    (π : H →* Λ) (B C : Λ) : Prop where
  first : B ∈ frobeniusSpan l p s π
  second : C ∈ frobeniusSpan l p s π
  vanish : InertiaUnit s π → B = 0 ∧ C = 0

theorem inertia_empty {H : Subgroup (GK K)} {s : ClosureValuationSubring K}
    {d : ℕ} {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {Y}
    (a : IsInertiaInvariantRoots p H f s Y) (g : H) (hg : InertAt g.1 s)
    (u : IsUnit (1 - f g)) : Y = 0 := by
  obtain ⟨k,b,A,inj,eq,_,rfl⟩ := a
  cases k with
  | zero => simp [Matrix.charpoly_isEmpty]
  | succ n =>
    have zero (v : Fin (n+1) → PadicAlgClosure₃ l) : v = 0 := by
      apply inj
      apply mulVec_injective_of_isUnit u
      have e := (eq _).mp ⟨v,rfl⟩ g.1 g.2 hg
      rw [sub_mulVec,one_mulVec,e,sub_self,mulVec_zero,mulVec_zero]
    exact (one_ne_zero (zero 1)).elim

theorem local_polynomials (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (H : Subgroup (GK K)) (s : ClosureValuationSubring K)
    (hH : IsOpenGaloisSubgroup₂ H) (hs : s ≠ ⊤)
    (π : H →* Λ) (ho : IsOpen (π.ker : Set H)) :
    ∃ B C : Λ, LocalPair l p s π B C ∧ ∀ d (ρ : Λ →ₐ[PadicAlgClosureIntegers₅ l] Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l))
      (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) Y Yv,
      IsEllAdicRepUnramifiedOff H Set.univ f → (∀ g : H, f g = ρ (π g)) →
      IsInertiaInvariantRoots p H f s Y → IsInertiaInvariantRoots p H (du f) s Yv →
      (ρ B).charpolyRev * pp (Y.map ((p : PadicAlgClosure₃ l) ^ dg p H s / ·)) =
        (ρ C).charpolyRev * pp Yv := by
  by_cases unit : InertiaUnit s π
  · refine ⟨0,0,⟨Submodule.zero_mem _,Submodule.zero_mem _,fun _ => ⟨rfl,rfl⟩⟩,?_⟩
    intro d ρ f Y Yv _ hm a b
    obtain ⟨g,i,u⟩ := unit
    have t : IsUnit (1 - f g) := by rw [hm,← map_one ρ,← map_sub]; exact u.map ρ
    have t' : IsUnit (1 - du f (g⁻¹ : H)) := by
      rw [du,Subgroup.coe_inv,inv_inv,← transpose_one,← transpose_sub]
      rw [Matrix.isUnit_iff_isUnit_det,det_transpose,← Matrix.isUnit_iff_isUnit_det]
      exact t
    rw [inertia_empty a g i t,inertia_empty b g⁻¹ (InertiaFrobeniusProduct.inv i) t',
      Multiset.map_zero]
  obtain ⟨B,C,m,n,e⟩ := local_operators h H s hH hs π ho
  refine ⟨B,C,⟨m,n,fun h => (unit h).elim⟩,fun d ρ f Y Yv hf hm a b => psm_identity _ _ _ _ fun k hk => ?_⟩
  rw [e d ρ f Y Yv hf hm a b k hk,pow_mul]
  simp [psm,div_eq_mul_inv,mul_pow,Multiset.sum_map_mul_left]

open PadicSections.G.PurityGeneralLinear

def localProduct {R : Type} [CommRing R] {d : ℕ} {H : Subgroup (GK K)}
    (p : ℕ) (S : Finset (PlaceOrbitQuotient H)) (ρ : Λ →+* Matrix (Fin d) (Fin d) R)
    (B : PlaceOrbitQuotient H → Λ) : R[X] :=
  ∏ o ∈ S, expand R (dg p H o.out) (ρ (B o)).charpolyRev

theorem operator_duality (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (H : Subgroup (GK K)) (Z : ValuationSubringSet K)
    (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite)
    (π : H →* Λ) (hoπ : IsOpen (π.ker : Set H)) :
    ∃ (S : Finset (PlaceOrbitQuotient H)) (B C : PlaceOrbitQuotient H → Λ),
    (∀ o, o ∈ S ↔ o.out ≠ ⊤ ∧ below o.out ∈ Z) ∧
    (∀ o ∈ S, LocalPair l p o.out π (B o) (C o)) ∧
    ∀ d (ρ : Λ →ₐ[PadicAlgClosureIntegers₅ l] Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l))
      (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) U V,
      IsEllAdicRepUnramifiedOff H Z f → (∀ g : H, du f g = ρ (π g)) →
      TraceSumsEqPowerSumDifference p H Z f U 0 →
      TraceSumsEqPowerSumDifference p H Z (du f) V 0 →
      pp U * localProduct p S ρ.toRingHom C =
        pp (V.map ((p : PadicAlgClosure₃ l) / ·)) * localProduct p S ρ.toRingHom B := by
  have hE := fundamentalIdentity_holds
  have q := (hE l p ka K h H hH).2
  have fin := LocalFrobenius.fin_r (fun J j => (hE l p ka K h J j).2) hH hZ
  let S := fin.toFinset
  choose! B C pair op using fun o : PlaceOrbitQuotient H => fun ho : o ∈ S =>
    local_polynomials h H o.out hH (fin.mem_toFinset.mp ho).1 π hoπ
  refine ⟨S,B,C,fun _ => fin.mem_toFinset,pair,?_⟩
  intro d ρ f U V hf hm hU hV
  have hd := DualityPart03.isEllAdicRepUnramifiedOff_dual hf
  have hd' : IsEllAdicRepUnramifiedOff H Set.univ (du f) :=
    ⟨hd.1,hd.2.1,hd.2.2.1,by rintro g _ ⟨s,⟨_,e⟩,_⟩; exact (e trivial).elim⟩
  choose! Y hy using fun s hs => exists_isY₂ hf.1 (q s hs).1 (q s hs).2.1.2.1
  choose! Yv hv using fun s hs => exists_isY₂ hd.1 (q s hs).1 (q s hs).2.1.2.1
  let D := fun s => (Yv s).map ((p : PadicAlgClosure₃ l) ^ dg p H s / ·)
  have e := join5d.2.2.2.2.1 l p ka K h H Z d f U 0 V 0 Y Yv hH hZ hf hU hV
    (fun s hs => ⟨hy s hs,hv s hs⟩)
  have ee : pp U * lc p H Z D = pp (V.map ((p : PadicAlgClosure₃ l) / ·)) * lc p H Z Y := by
    simpa only [Multiset.map_zero,show pp (0 : Multiset (PadicAlgClosure₃ l)) = 1 by simp [pp],
      mul_one] using e
  have LC (W : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l)) :
      lc p H Z W = ∏ o ∈ S, expand _ (dg p H o.out) (pp (W o.out)) :=
    finprod_mem_eq_finite_toFinset_prod _ fin
  have a : localProduct p S ρ.toRingHom B * lc p H Z D =
      localProduct p S ρ.toRingHom C * lc p H Z Y := by
    unfold localProduct
    rw [LC,LC,
      ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun o ho => ?_
    have hs := (fin.mem_toFinset.mp ho).1
    have t := op o ho d ρ (du f) (Yv o.out) (Y o.out) hd' hm (hv _ hs)
      (by rw [show du (du f) = f by funext g; simp [du]]; exact hy _ hs)
    rw [← map_mul,← map_mul]
    exact congrArg (expand _ _) t
  have nz : lc p H Z D ≠ 0 := by
    rw [LC]
    refine Finset.prod_ne_zero_iff.mpr fun o ho => ?_
    have hdeg := (q o.out (fin.mem_toFinset.mp ho).1).2.1.1
    exact (map_ne_zero_iff _ (Polynomial.expand_injective (show 0 < dg p H o.out from hdeg))).mpr
      (fun hz => by have := (ld_pp_sr_psm (D o.out)).1; simp [hz] at this)
  apply mul_right_cancel₀ nz
  linear_combination localProduct p S ρ.toRingHom C * ee - pp (V.map ((p : PadicAlgClosure₃ l) / ·)) * a

open Lean in
run_cmd do
  for name in [``psm_identity,``inertia_empty,``local_polynomials,``operator_duality] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
