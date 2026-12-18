/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:54:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SignedOrbitTrace
public import CatLib.FusionCategory.Frobenius.OrbitTraceLattice

/-! # Projected traces as divisibility certificates

Restrict the coordinates of the trace vector of an arbitrary subcategory
orbit to the acting labels. The resulting vector evaluates to the dimension
of the subcategory. Any integral elimination of that vector suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

attribute [local instance] ClosedSimpleClasses.fusionCategory
local notation "M" => signedCoefficient C

def projectedTrace (S : ClosedSimpleClasses ℂ C) (y : I) : I → ℤ :=
  fun a => if S.mem a then traceVector C (orbit (B) S.mem y) a else 0

theorem evaluate_projectedTrace (S : ClosedSimpleClasses ℂ C) (y : I) :
    evaluate C (projectedTrace S y) = S.categoricalDim := by
  have eq : evaluate C (projectedTrace S y) =
      ∑ a ∈ univ.filter S.mem, (traceVector C (orbit (B) S.mem y) a : ℂ) * d a := by
    simp [evaluate,projectedTrace,sum_filter,ite_mul]
  rw [eq,← evaluate_subcategory,evaluate_trace]
  simp only [traceVector,Finset.sum_apply,Int.cast_sum,sum_mul]
  rw [sum_comm]
  exact OrbitProjector.signed_trace S y

variable (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (x : SimpleClass C)

/-- No sphericality, terminal stage, or relation between x and y is needed. -/
theorem of_projected_trace (S : ClosedSimpleClasses ℂ C) (y : I)
    (h : projectedTrace S y ∈ relations C (bad C x)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  let := SimpleClass.fintype ℂ S.Category
  have nz : S.categoricalDim ≠ 0 := by
    rw [S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
    exact categoricalDimOfIso_ne_zero (C := S.Category) ℂ (simpleDoubleDualIso ℂ)
  have g := evaluate_relation C x h
  rw [evaluate_projectedTrace] at g
  rw [norm_eq C s,← div_pow]
  apply IsIntegral.pow
  simpa only [div_mul_div_cancel₀ nz] using (S.globalIndex_isIntegral s).mul g

/-- The signed orbit test depends only on the label set and the signed rules. -/
def ProjectedTest (V : Set I) : Prop :=
  ∀ S : ClosedSimpleClasses ℂ C, ∀ y, projectedTrace S y ∉ relations C V

theorem projected_of_failure
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ProjectedTest (bad C x) :=
  fun S y h => fail (of_projected_trace s x S y h)

/-- If an orbit disappears, a surviving actor outside S has nonzero
total signed trace on that orbit. -/
theorem ProjectedTest.escape {V : Set I} (test : ProjectedTest V)
    (dual : ∀ i, fusionDualClass ℂ i ∈ V ↔ i ∈ V)
    (S : ClosedSimpleClasses ℂ C) (y : I)
    (lost : ∀ i ∈ orbit (B) S.mem y, i ∉ V) :
    ∃ a ∈ V, ¬ S.mem a ∧ traceVector C (orbit (B) S.mem y) a ≠ 0 := by
  by_contra! no
  let O := orbit (B) S.mem y
  let Q := relations C (V)
  have all : traceVector C O ∈ Q := by
    apply Q.sum_mem
    intro i hi
    have di : fusionDualClass ℂ i ∉ V := by
      rw [dual]; exact lost i (mem_filter.mp hi).2
    have eq : (fun a => M a i i) = M i (fusionDualClass ℂ i) := by
      funext a
      exact (signed_square C i a).symm
    rw [eq]
    exact Submodule.subset_span (Or.inr (Or.inl ⟨_,di,i,rfl⟩))
  let r := traceVector C O - projectedTrace S y
  have rest : r ∈ Q := by
    have eq : r = ∑ a, r a • (Pi.single a 1 : I → ℤ) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    rw [eq]
    apply Q.sum_mem
    intro a _
    by_cases ha : a ∈ V
    · have z : r a = 0 := by
        by_cases hs : S.mem a
        · simp [r,projectedTrace,hs,O]
        simp [r,projectedTrace,hs,O,no a ha hs]
      rw [z,zero_smul]
      exact Q.zero_mem
    exact Q.smul_mem _ (Submodule.subset_span (Or.inl ⟨a,ha,rfl⟩))
  apply test S y
  simpa only [r,sub_sub_cancel] using Q.sub_mem all rest

theorem trace_loop {U : Set I} {a : I} (nz : traceVector C U a ≠ 0) :
    ∃ i ∈ U, (B).Occurs a i i := by
  by_contra! no
  apply nz
  rw [traceVector,Finset.sum_apply]
  apply sum_eq_zero
  intro i hi
  by_contra ne
  exact (signed_weights C).support a i i (by exact_mod_cast ne) (no i (mem_filter.mp hi).2)

theorem ProjectedTest.generates {V : Set I} (test : ProjectedTest V)
    (dual : ∀ i, fusionDualClass ℂ i ∈ V ↔ i ∈ V)
    {T : Set I} (cl : (B).IsClosedSupport T) :
    (B).Generated (T ∩ V) = T := by
  let U := T ∩ V
  let S : ClosedSimpleClasses ℂ C := {
    mem := (B).Generated U
    unit := .unit (by rw [← show (B).basis (fusionUnitClass ℂ) = 1 from fusionClassBasis_unit ℂ]; simp)
    dual := fun _ hi => .dual hi
    mul := fun _ _ _ ha hb e => .mul ha hb ((Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr e)) }
  have sub : {i | S.mem i} ⊆ T := (B).generated_subset cl Set.inter_subset_left
  refine Set.Subset.antisymm sub fun y hy => ?_
  by_contra miss
  have within (i : I) (hi : i ∈ orbit (B) S.mem y) : i ∈ T ∧ i ∉ V := by
    obtain ⟨a,ha,e⟩ := hi
    have it := cl.mul (sub ha) hy e
    exact ⟨it,fun bi => miss ((closed_labels S).mul ((closed_labels S).dual ha)
      (show S.mem i from .of_mem ⟨it,bi⟩) (((B).occurs_left_dual ..).mp e))⟩
  obtain ⟨a,ba,out,nz⟩ := test.escape dual S y (fun i hi => (within i hi).2)
  obtain ⟨i,hi,occ⟩ := trace_loop nz
  have it := (within i hi).1
  exact out (.of_mem ⟨cl.mul it (cl.dual it) (((B).occurs_right_dual ..).mp occ),ba⟩)

/-- For every subcategory and every failure, the simples inside it whose
dimensions are not divisible by the target dimension generate it. -/
theorem bad_generates
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)))
    {T : Set I} (cl : (B).IsClosedSupport T) :
    (B).Generated (T ∩ bad C x) = T :=
  (projected_of_failure s x fail).generates (fun i => by simp [bad,simpleDimension_dual]) cl

theorem of_local_generation_gap {T : Set I} (cl : (B).IsClosedSupport T)
    (gap : (B).Generated (T ∩ bad C x) ≠ T) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Classical.byContradiction fun fail => gap (bad_generates s x fail cl)

end CatLib.Frobenius.Tower
