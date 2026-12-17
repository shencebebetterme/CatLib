/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:01:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningHighest
public import CatLib.HopfAlgebra.Quantum.MinusculeSimple

/-! # Rank-one highest modules below the local factorial zero

With one simple root, triangular spanning reduces to a single string.
If the highest vector is nonzero, the divided lowering string is a basis.
Raising to the largest occupied order shows that every nonzero vector is
cyclic, proving simplicity of the resulting finite representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory Finset
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι : Type u} [Field k] [Subsingleton ι] (D : Datum k ι) (a : ι → ℕ)
  (i : ι) (hi : quantumFactorial (D.param i) (a i) ≠ 0)
local notation "π" => project D a
local notation "v₀" => highestVector D a
local notation "ρ" => ModuleRep.ρ (highestQuotient D a)
local notation "M" => ModuleRep.V (highestQuotient D a)

/-- The successive divided powers on the highest vector. -/
def loweringString (j : Fin (a i + 1)) : M := ρ (dp D .neg i j) v₀

include hi in
theorem rankOne_span :
    Submodule.span k (Set.range (loweringString D a i)) = ⊤ := by
  apply top_unique
  intro y _
  have ha (j : ι) : quantumFactorial (D.param j) (a j) ≠ 0 := by
    rw [Subsingleton.elim j i]
    exact hi
  obtain ⟨f,hf,rfl⟩ := highestVector_cyclic_negative D a ha y
  let U := Submodule.span k (Set.range (loweringString D a i))
  suffices ∀ n, π (dp D .neg i n * f) ∈ U by
    simpa only [dp_zero, one_mul, project_eq_action] using this 0
  refine rootPart_induction D .neg (P := fun f => ∀ n, π (dp D .neg i n * f) ∈ U)
    hf ?_ ?_ ?_ ?_
  · intro n
    rw [mul_one, project_eq_action]
    by_cases h : n ≤ a i
    · exact Submodule.subset_span ⟨⟨n, Nat.lt_succ_of_le h⟩,rfl⟩
    · rw [highestVector_neg D a i n (lt_of_not_ge h)]
      exact U.zero_mem
  · intro c f ih n
    rw [mul_smul_comm, map_smul]
    exact U.smul_mem c (ih n)
  · intro f g ih ig n
    rw [mul_add, map_add]
    exact U.add_mem (ih n) (ig n)
  · intro j m f ih n
    rw [Subsingleton.elim j i, ← mul_assoc, dp_mul, smul_mul_assoc, map_smul]
    exact U.smul_mem _ (ih _)

include hi in
theorem rankOne_finite : FiniteDimensional k M := by
  apply Module.Finite.of_fg_top
  rw [← rankOne_span D a i hi]
  exact Submodule.fg_span (Set.finite_range _)

/-- The universal cyclic module regarded as a finite-dimensional representation. -/
def rankOneRep : FiniteModuleRep k (Specialized D) where
  V := M
  finite := rankOne_finite D a i hi
  «ρ» := ρ

theorem rankOneRep_highest : BoundedHighest D a (rankOneRep D a i hi) v₀ :=
  ⟨⟨highestVector_weight D a, highestVector_pos D a⟩, highestVector_neg D a⟩

variable (hv : highestVector D a ≠ 0)

/-- The divided-power basis of the entire universal highest module in rank one. -/
def rankOneBasis : Module.Basis (Fin (a i+1)) k M :=
  Module.Basis.mk (highestVector_string_independent D a hv i hi) (rankOne_span D a i hi).ge

@[simp] theorem rankOneBasis_apply (j : Fin (a i+1)) :
    rankOneBasis D a i hi hv j = ρ (dp D .neg i j) v₀ :=
  Module.Basis.mk_apply _ _ _

include hi hv in
theorem rankOne_finrank : Module.finrank k M = a i+1 := by
  rw [Module.finrank_eq_card_basis (rankOneBasis D a i hi hv), Fintype.card_fin]

local notation "B₀" => rankOneBasis D a i hi hv

theorem rankOneBasis_raise (r : Fin (a i+1)) (n : ℕ) (hn : n ≤ r.val) :
    ρ (dp D .pos i n) (B₀ r) =
      quantumChoose (D.param i) (a i - (r.val-n)) n •
        B₀ ⟨r.val-n,by omega⟩ := by
  have h := highestVector_string D a i hi (r.val-n) n (by omega)
  rw [Nat.sub_add_cancel hn] at h
  rw [rankOneBasis_apply, rankOneBasis_apply]
  exact h

theorem rankOneBasis_lower (r : Fin (a i+1)) (n : ℕ) (hn : n+r.val ≤ a i) :
    ρ (dp D .neg i n) (B₀ r) =
      quantumChoose (D.param i) (n+r.val) n • B₀ ⟨n+r.val,by omega⟩ := by
  rw [rankOneBasis_apply, rankOneBasis_apply, ← Module.End.mul_apply, ← map_mul,
    dp_mul, map_smul, LinearMap.smul_apply]

/-- The integral grading has degrees `a, a-2, …, -a`. -/
def rankOneWeightBasis : WeightBasis D (rankOneRep D a i hi) (Fin (a i+1)) where
  basis := B₀
  degree r l := a l - (r.val : ℤ) * 2
  toral r := by
    erw [rankOneBasis_apply]
    have h := hasWeight_dp D (rankOneRep_highest D a i hi).weight .neg i r.val
    have e : (fun l => (a l : ℤ)) + displacement D .neg i r.val =
        fun l => a l - (r.val : ℤ) * 2 := by
      funext l
      rw [Subsingleton.elim l i]
      simp [displacement, D.diag, sub_eq_add_neg]
    rw [e] at h
    exact h
  shift s j n r t ht := by
    have hji := Subsingleton.elim j i
    subst j
    change (B₀).repr (ρ (dp D s i n) (B₀ r)) t ≠ 0 at ht
    have coord (w : Fin (a i+1)) (c : k) (h : (B₀).repr (c • B₀ w) t ≠ 0) : w = t := by
      by_contra hw
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        ite_eq_right hw, smul_zero] at h
      exact h rfl
    cases s with
    | pos =>
      by_cases h : n ≤ r.val
      · rw [rankOneBasis_raise D a i hi hv r n h] at ht
        obtain rfl := (coord _ _ ht).symm
        funext l
        rw [Subsingleton.elim l i]
        simp only [Pi.add_apply, displacement, D.diag]
        omega
      · have e : ρ (dp D .pos i n) (ρ (dp D .neg i r.val) v₀) = 0 :=
          (rankOneRep_highest D a i hi).toHighest.dp_action_zero D i (lt_of_not_ge h)
        rw [rankOneBasis_apply D a i hi hv r, e, map_zero, Finsupp.zero_apply] at ht
        exact (ht rfl).elim
    | neg =>
      by_cases h : n+r.val ≤ a i
      · rw [rankOneBasis_lower D a i hi hv r n h] at ht
        obtain rfl := (coord _ _ ht).symm
        funext l
        rw [Subsingleton.elim l i]
        simp only [Pi.add_apply, displacement, D.diag]
        omega
      · rw [rankOneBasis_apply D a i hi hv r, ← Module.End.mul_apply, ← map_mul, dp_mul,
          map_smul, LinearMap.smul_apply, highestVector_neg D a i _ (lt_of_not_ge h),
          smul_zero, map_zero, Finsupp.zero_apply] at ht
        exact (ht rfl).elim

include hi hv in
private theorem rankOne_raise {y : M} (hy : y ≠ 0) :
    ∃ r : Specialized D, ρ r y = v₀ := by
  classical
  let B := rankOneBasis D a i hi hv
  let c := B.repr y
  have hsum : ∑ j, c j • B j = y := B.sum_repr y
  have hne : c.support.Nonempty := by
    by_contra he
    apply hy
    rw [← hsum]
    exact sum_eq_zero fun j _ => by
      have hj : c j = 0 := by
        by_contra h
        exact he ⟨j, Finsupp.mem_support_iff.mpr h⟩
      rw [hj, zero_smul]
  let m := c.support.max' hne
  have hm : c m ≠ 0 := Finsupp.mem_support_iff.mp (max'_mem _ hne)
  have hma : m.val ≤ a i := Nat.le_of_lt_succ m.isLt
  have hq := hi
  rw [← quantumChoose_mul_factorials (D.param i) (a i) m hma, mul_ne_zero_iff] at hq
  refine ⟨(c m * quantumChoose (D.param i) (a i) m)⁻¹ • dp D .pos i m, ?_⟩
  rw [map_smul, LinearMap.smul_apply, ← hsum, map_sum, sum_eq_single_of_mem m (mem_univ _)]
  · unfold B
    rw [map_smul, rankOneBasis_apply]
    have h := highestVector_string D a i hi 0 m (by omega)
    rw [zero_add, Nat.sub_zero, dp_zero, map_one, Module.End.one_apply] at h
    rw [h, smul_smul (c m), inv_smul_smul₀ (mul_ne_zero hm hq.1)]
  · intro j _ hj
    by_cases h : c j = 0
    · rw [h, zero_smul, map_zero]
    have hjm : j < m := lt_of_le_of_ne (le_max' _ _ (Finsupp.mem_support_iff.mpr h)) hj
    unfold B
    rw [map_smul, rankOneBasis_apply, ← Module.End.mul_apply, ← map_mul, dp_straightening,
      min_eq_right (Fin.le_def.mp hjm.le), map_sum, LinearMap.sum_apply]
    have : j.val < m.val := hjm
    apply smul_eq_zero_of_right
    refine sum_eq_zero fun l hl => ?_
    rw [mem_range] at hl
    rw [map_mul, Module.End.mul_apply, highestVector_pos D a i _ (by omega), map_zero]

include hv in
theorem rankOne_simple : Simple (rankOneRep D a i hi) := by
  refine FiniteModuleRep.simple_of_cyclic _ v₀ hv ?_
  intro y hy z
  obtain ⟨r,hr⟩ := rankOne_raise D a i hi hv hy
  obtain ⟨s,hs⟩ := highestVector_cyclic D a z
  exact ⟨s*r, by change ρ (s*r) y = z; rw [map_mul, Module.End.mul_apply, hr, hs]⟩

end CatLib.QuantumGroup.Lusztig
