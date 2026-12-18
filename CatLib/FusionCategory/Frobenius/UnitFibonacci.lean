/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:01:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UnitStage
public import CatLib.FusionCategory.Frobenius.FibonacciPairs
public import CatLib.FusionCategory.Frobenius.CubicMotion

/-! # A Fibonacci actor and a moving actor in the same subcategory -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
open DeligneExchange BalancedCover
local notation "M" => simpleFusionMatrix ℂ
local notation "e₀" => fusionUnitClass (C := C) ℂ

theorem fib_rule (h : FibonacciLoop a) (j : I) :
    M a j a = (if j = e₀ then 1 else 0) + (if j = a then 1 else 0) := by
  have unit (i : I) : M a i e₀ = if i = a then 1 else 0 := by
    rw [← coeff_eq]
    change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ a * fusionClassBasis ℂ e₀) i = _
    rw [fusionClassBasis_unit,mul_one,Module.Basis.repr_self,Finsupp.single_apply]
    simp [eq_comm]
  have t := congrArg (fun A : Matrix I I ℤ => A j e₀) h.matrix
  change (M a * M a) j e₀ = (1 + M a) j e₀ at t
  simpa [Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply,unit,mul_ite] using t

theorem fib_quadratic (h : FibonacciLoop a) : Quadratic C a := by
  refine ⟨?_,h.dual,fun j hj => ?_⟩
  · intro eq
    have t := h.fp
    rw [eq,Perron.f,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit] at t
    norm_num at t
  by_contra! no
  have nz : M a j a ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.cast_ne_zero.mp ((Perron.occurs ..).mp hj))
  simp [fib_rule h,no.1,no.2] at nz

theorem fib_inside (h : FibonacciLoop a) (n : ℕ) (x : I) : a ∈ unitActors n x := by
  have q := fib_quadratic h
  refine ⟨h.stage _,fun i _ j ij => ⟨ratio C i j (quadratic_reachable C q ij),?_⟩⟩
  apply ratio C j i
  apply quadratic_reachable C q
  have dual : (B).dual a = a := h.dual
  simpa only [dual] using ((B).occurs_left_dual a i j).mp ij

theorem fib_equation (h : FibonacciLoop a) :
    pivotalDimension ℂ p a.rep ^ 2 = 1 + pivotalDimension ℂ p a.rep := by
  have eq (j : I) : (N a.rep a.rep j.rep : ℂ) =
      (if j = e₀ then 1 else 0) + (if j = a then 1 else 0) := by
    have t := fib_rule h j
    change (N a.rep a.rep j.rep : ℤ) = _ at t
    exact_mod_cast t
  rw [sq,← pivotalDimension_tensor,pivotalDimension_sum_simples]
  change ∑ j : I, (N a.rep a.rep j.rep : ℂ) * δ j = _
  have du : pivotalDimension ℂ p (e₀).rep = 1 :=
    (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  simp [eq,add_mul,sum_add_distrib,ite_mul,du]

include hs in
theorem fib_motion (h : FibonacciLoop a) :
    (∀ σ : ℂ ≃ₐ[ℚ] ℂ, (σ^2) (d a) = d a) ∧ ∃ ρ : ℂ ≃ₐ[ℚ] ℂ, ρ (d a) ≠ d a := by
  let z := pivotalDimension ℂ p a.rep
  have poly : z^2 = 1+z := fib_equation p h
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : (σ^2) z = z := by
    have other := congrArg σ poly
    rw [map_pow,map_add,map_one] at other
    have eq : (σ z - z) * (σ z + z - 1) = 0 := by linear_combination other - poly
    rw [pow_two,AlgEquiv.mul_apply]
    rcases mul_eq_zero.mp eq with e|e
    · rw [sub_eq_zero.mp e,sub_eq_zero.mp e]
    have e : σ z = 1-z := by linear_combination e
    rw [e,map_sub,map_one,e,sub_sub_cancel]
  have moved : ∃ ρ : ℂ ≃ₐ[ℚ] ℂ, ρ z ≠ z := by
    by_contra! fix
    obtain ⟨k,hk⟩ := integer_of_fixed_complex (pivotalDimension_isIntegral ℂ p a.rep) fix
    change (k : ℂ) = z at hk
    rw [← hk] at poly
    have e : k^2 = 1+k := by exact_mod_cast poly
    rcases show k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k by omega with c|c|c|c <;> nlinarith
  obtain ⟨ρ,mv⟩ := moved
  have sq : z^2 = d a^2 := pivotal_square p hs a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with t|t
  · rw [← t]; exact ⟨fixed,ρ,mv⟩
  rw [show d a = -z from by rw [t,neg_neg]]
  exact ⟨fun σ => by rw [map_neg,fixed],ρ,by rw [map_neg]; exact fun eq => mv (neg_injective eq)⟩

theorem stable (S : ClosedSimpleClasses ℂ C) (ha : S.mem a) :
    ∀ w ∈ space {i | S.mem i}, d a * w ∈ space {i | S.mem i} := by
  intro w hw
  unfold space at hw
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [← (signed_weights C).row]
    apply Submodule.sum_mem
    intro j _
    by_cases nz : (signedCoefficient C a i.val j : ℂ) = 0
    · rw [nz,zero_mul]; exact Submodule.zero_mem _
    have mem := (closed_labels S).mul ha (mem_filter.mp i.property).2
      ((signed_weights C).support a i.val j nz)
    simpa only [Rat.smul_def,Rat.cast_intCast] using
      (space {i | S.mem i}).smul_mem (signedCoefficient C a i.val j : ℚ)
        (member (U := {i | S.mem i}) mem)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
  | smul c a _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h

include hs in
theorem six_degree (h : FibonacciLoop a) (S : ClosedSimpleClasses ℂ C)
    (ha : S.mem a) (hb : S.mem b) (σ : ℂ ≃ₐ[ℚ] ℂ) (move : (σ^4) (d b) ≠ d b) :
    6 ≤ degree {i | S.mem i} := by
  obtain ⟨fix,ρ,other⟩ := fib_motion p hs h
  let W := space {i | S.mem i}
  have mem : d a ∈ W := member ha
  let : Nontrivial W := ⟨⟨⟨_,mem⟩,0,fun e => (signed_weights C).nonzero a
    (congrArg Subtype.val e)⟩⟩
  exact six_of_stable_span W _ _ (stable S hb) (stable S ha) (σ^2) ρ
    (by rw [← pow_mul]; exact move) (fix σ) other

variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ} {l : ℕ}
include hs in
theorem six_both (h : FibonacciLoop a)
    (k : ReductionKernel s V Q) (test : PrimeOrbit.Test V l) (out : x ∉ V)
    (hb : b ∈ unitActors (n+1) x) (σ : ℂ ≃ₐ[ℚ] ℂ) (move : (σ^4) (d b) ≠ d b) :
    6 ≤ (PrimeOrbit.survivors V n x).card ∧
    (PrimeOrbit.survivors V n x).card + 6 ≤ (univ.filter (· ∈ piece C (n+1) x)).card := by
  have big : 6 ≤ degree (unitActors (n+1) x) := by
    rw [show unitActors (n+1) x = {i | (unitStage (n+1) x).mem i} from
      Set.ext fun _ => unitStage_iff.symm]
    exact six_degree p hs h _ (unitStage_iff.mpr (fib_inside h _ _)) (unitStage_iff.mpr hb) σ move
  obtain ⟨lo,hi⟩ := bounds p hs k test out n
  exact ⟨big.trans lo,(Nat.add_le_add_left big _).trans hi⟩

end OrbitDegree
end CatLib.Frobenius.Tower
