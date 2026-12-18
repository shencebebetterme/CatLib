/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:15:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActorRestrictions
public import CatLib.FusionCategory.Frobenius.GoldenMinor

/-! # Symmetry and Fibonacci blocks of the full-span action -/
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
open DeligneExchange
local notation "M" => simpleFusionMatrix ℂ
local notation "e₀" => fusionUnitClass (C := C) ℂ
open PrimeOrbit
variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ} {l m : ℕ}
variable {i j r : SimpleClass C}
local notation "P" => product

theorem product_inside (hb : b ∈ T n) (hi : i ∈ piece C n x) (nz : P b i j ≠ 0) :
    j ∈ piece C n x :=
  trans (B) (closed_stage (B) n) hi ⟨b,hb,(Perron.occurs ..).mpr
    (Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp nz))⟩

theorem pivot_product (b i : I) : value (δ) (P b i) = δ b * δ i := by
  simp only [value,LinearMap.coe_mk,AddHom.coe_mk,product,Int.cast_natCast]
  exact (pivotalDimension_sum_simples ℂ p (b.rep ⊗ i.rep)).symm.trans
    (pivotalDimension_tensor ℂ p b.rep i.rep)

include hs in
theorem compare_rows
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    {u v : I → ℤ} (hu : ∀ j, u j ≠ 0 → j ∈ piece C n x)
    (hv : ∀ j, v j ≠ 0 → j ∈ piece C n x)
    (eq : value (δ) u = value (δ) v) : u = v := by
  let S := univ.filter (· ∈ piece C n x)
  let w (j : S) := δ j.val
  have li : LinearIndependent ℚ w := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    refine le_antisymm ?_ (finrank_range_le_card _)
    rw [Fintype.card_coe]
    apply full.trans
    have le : orbitSpan n x ≤ Submodule.span ℚ (Set.range w) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have t : pivotalDimension ℂ p j.val.rep ∈ Submodule.span ℚ (Set.range w) :=
        Submodule.subset_span ⟨j,rfl⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs j.val) with e|e
      · rwa [e] at t
      rwa [e,Submodule.neg_mem_iff] at t
    let := FiniteDimensional.span_of_finite ℚ (Set.finite_range w)
    exact Submodule.finrank_mono le
  have eval (r : I → ℤ) (hr : ∀ j, r j ≠ 0 → j ∈ piece C n x) :
      Fintype.linearCombination ℚ w (fun j => (r j.val : ℚ)) = value (δ) r := by
    simp only [Fintype.linearCombination_apply,w,Rat.smul_def,Rat.cast_intCast]
    refine (sum_subtype S (by simp : ∀ i, i ∈ S ↔ i ∈ S)
      (fun i => (r i : ℂ) * δ i)).symm.trans (sum_subset (subset_univ S) ?_)
    intro j _ miss
    have z : r j = 0 := by
      by_contra nz
      exact miss (mem_filter.mpr ⟨mem_univ _,hr _ nz⟩)
    rw [z,Int.cast_zero,zero_mul]
  have e := (linearIndependent_iff_injective_fintypeLinearCombination.mp li)
    ((eval u hu).trans (eq.trans (eval v hv).symm))
  funext j
  by_cases mem : j ∈ piece C n x
  · exact_mod_cast (show (u j : ℚ) = v j from congrFun e ⟨j,mem_filter.mpr ⟨mem_univ _,mem⟩⟩)
  exact (not_not.mp (mt (hu j) mem)).trans (not_not.mp (mt (hv j) mem)).symm

include hs in
theorem symmetric_row
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hb : b ∈ T n) (hi : i ∈ piece C n x) (j : I) : P b i j = P b j i := by
  have eq : P b i = P (fusionDualClass ℂ b) i := by
    apply compare_rows p hs full (fun _ => product_inside hb hi)
      (fun _ => product_inside ((closed_stage (B) n).dual hb) hi)
    have du : pivotalDimension ℂ p ((B).dual b).rep = pivotalDimension ℂ p b.rep :=
      (pivotalDimension_dual_conj p b).trans (sphericalDimension_real p hs b.rep)
    simp only [pivot_product,du]
  rw [eq,product,dual_nat]
  rfl

def block (h : FibonacciLoop a) (b i j : I) : Golden.Coeff := (P b i j,P b i (h.mate j))

variable {R : Type} [CommRing R] {w : SimpleClass C → R}

def Multiplicative (w : I → R) := ∀ c i, value w (P c i) = w c * w i

theorem Fibonacci_value (h : FibonacciLoop a) (hw : Multiplicative w) (lo : M a i i = 0) :
    w (h.mate i) = w a * w i := by
  rw [← hw a i]
  change _ = ∑ j : I, (P a i j : R) * w j
  rw [sum_eq_single_of_mem _ (mem_univ (h.mate i))]
  · rw [show P a i (h.mate i) = 1 from h.edge i,Int.cast_one,one_mul]
  intro j _ ne
  have eq : P a i j = 0 := by
    by_cases e : j = i
    · subst j; exact lo
    exact (h.unique i).choose_spec.2.2 j e ne
  rw [eq,Int.cast_zero,zero_mul]

theorem fib_poly (h : FibonacciLoop a) (hw : Multiplicative w)
    (unit : w (fusionUnitClass ℂ) = 1) : w a ^ 2 = 1 + w a := by
  rw [sq,← hw a a]
  change ∑ j : I, (M a j a : R) * w j = _
  simp [fib_rule h,add_mul,sum_add_distrib,ite_mul,unit]

include hs in
theorem block_formula (h : FibonacciLoop a)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hb : b ∈ T n) (hi : i ∈ piece C n x) (lo : M a i i = 0) (j : I) :
    P b (h.mate i) j = M a j j * P b i j + P b i (h.mate j) := by
  rw [← h.transform]
  suffices eq : P b (h.mate i) = ∑ k, P b i k • P a k from congrFun eq _
  apply compare_rows p hs full (fun _ => product_inside hb (h.piece_mem hi))
  · intro k nz
    rw [Finset.sum_apply] at nz
    obtain ⟨u,_,e⟩ := exists_ne_zero_of_sum_ne_zero nz
    rw [Pi.smul_apply,smul_eq_mul] at e
    exact product_inside (h.stage n) (product_inside hb hi (left_ne_zero_of_mul e))
      (right_ne_zero_of_mul e)
  simp only [pivot_product,map_sum,Fibonacci_value h (w := δ) (pivot_product p) lo]
  simp only [map_smul,pivot_product]
  simp only [zsmul_eq_mul]
  simp_rw [mul_left_comm _ (pivotalDimension ℂ p a.rep)]
  rw [← mul_sum]
  change _ = δ a * value (δ) (P b i)
  rw [pivot_product]

include hs in
theorem symmetric_block (h : FibonacciLoop a)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hb : b ∈ T n) (hi : i ∈ piece C n x) (li : M a i i = 0) (lj : M a j j = 0) :
    block h b i j = block h b j i := by
  apply Prod.ext (symmetric_row p hs full hb hi j)
  change P b i (h.mate j) = P b j (h.mate i)
  rw [← symmetric_row p hs full hb (h.piece_mem hi) j,
    block_formula p hs h full hb hi li,lj,zero_mul,zero_add]

include hs in
theorem thin_block (h : FibonacciLoop a)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hb : b ∈ T n) (hi : i ∈ piece C n x) (li : M a i i = 0) (lj : M a j j = 0)
    (thin : P b (h.mate i) (h.mate j) ≤ 1) : Golden.Thin (block h b i j) := by
  have uj := h.diagonals j
  rw [lj,zero_add] at uj
  rw [block_formula p hs h full hb hi li,uj,one_mul,h.involutive j,add_comm] at thin
  apply Golden.thin_of_sum (u := N b.rep i.rep j.rep) (v := N b.rep i.rep (h.mate j).rep)
  unfold product at thin
  exact_mod_cast thin

end OrbitDegree
end CatLib.Frobenius.Tower
