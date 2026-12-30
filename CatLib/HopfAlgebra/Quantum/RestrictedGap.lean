/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:59:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.FiniteType
public import CatLib.HopfAlgebra.Quantum.WeightHighest
public import CatLib.HopfAlgebra.Quantum.WeightCyclic
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningHighest

/-! # The simple-root strings through a restricted highest weight

Independence of the simple roots forces a lowering word contributing
to a simple-root string to use that node only. Multiplication of divided
powers works even when the quantum binomial coefficient is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.GradedHighest
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι : Type u} [Field k] [Fintype ι] {D : Datum k ι}
  {a : ι → ℕ} {X : WeightModule D} {x : X.obj.V} (hx : GradedHighest a X x)
local notation "C" => D.toCartanDatum
local notation "w" => (fun i => (a i : ℤ))

private theorem neg_shift (D : Datum k ι) (i : ι) (n : ℕ) :
    displacement D .neg i n = -D.toCartanDatum.toWeight ((n : ℤ) • Pi.single i 1) := by
  rw [CartanDatum.toWeight_smul,CartanDatum.toWeight_single]
  ext j
  simp [displacement,CartanDatum.simpleRoot]

theorem below_of_proj {μ : ι → ℤ} (proj : X.p.proj μ x = x) {r : Specialized D} (hr : r ∈ rootPart D .neg) (b : ι → ℤ)
    (hb : X.p.proj b (X.obj.ρ r x) ≠ 0) :
    ∃ ν : ι → ℤ, 0 ≤ ν ∧ b = μ - (C).toWeight ν := by
  revert b
  refine rootPart_induction D .neg (P := fun y => ∀ b, X.p.proj b (X.obj.ρ y x) ≠ 0 →
    ∃ ν : ι → ℤ, 0 ≤ ν ∧ b = μ - (C).toWeight ν) hr ?_ ?_ ?_ ?_
  · intro b hb
    rw [map_one,Module.End.one_apply] at hb
    have e := X.p.projectors.apply_of_mem (b := μ) ⟨x,proj⟩ b
    refine ⟨0,le_rfl,?_⟩
    rw [CartanDatum.toWeight_zero,sub_zero]
    by_contra h
    rw [ite_eq_right (Ne.symm h)] at e
    exact hb e
  · intro c y hy b hb
    apply hy b
    intro z
    rw [map_smul, LinearMap.smul_apply,map_smul,z,smul_zero] at hb
    contradiction
  · intro y z hy hz b hb
    by_cases h : X.p.proj b (X.obj.ρ y x) = 0
    · rw [map_add,LinearMap.add_apply,map_add,h,zero_add] at hb
      exact hz b hb
    exact hy b h
  · intro i n y hy b hb
    rw [map_mul,Module.End.mul_apply,WeightModule.proj_dp,neg_shift,sub_neg_eq_add] at hb
    obtain ⟨ν,hν,e⟩ := hy (b + (C).toWeight ((n : ℤ) • Pi.single i 1))
      (fun z => hb (by rw [z,map_zero]))
    refine ⟨ν + (n : ℤ) • Pi.single i 1,add_nonneg hν ?_,?_⟩
    · intro j
      simp [Pi.single_apply]
      split <;> simp
    · rw [CartanDatum.toWeight_add,← sub_sub,← e,add_sub_cancel_right]

variable (hc : D.toCartanDatum.IsFiniteType)
  (hf : ∀ i, quantumFactorial (D.param i) (a i) ≠ 0)

include hx hc in
private theorem proj_negative_of_not_nonneg {r : Specialized D} (hr : r ∈ rootPart D .neg)
    (ν : ι → ℤ) (hν : ¬ 0 ≤ ν) : X.p.proj (w - (C).toWeight ν) (X.obj.ρ r x) = 0 := by
  by_contra h
  obtain ⟨μ,hm,e⟩ := below_of_proj hx.proj hr _ h
  exact hν ((hc.toWeight_injective (sub_right_inj.mp e)).symm ▸ hm)

include hx hc in
private theorem string {r : Specialized D} (hr : r ∈ rootPart D .neg) (i : ι) (m : ℕ) :
    X.p.proj (w + displacement D .neg i m) (X.obj.ρ r x) ∈
      Submodule.span k {X.obj.ρ (dp D .neg i m) x} := by
  revert m
  refine (rootPart_induction D .neg (P := fun y => y ∈ rootPart D .neg ∧ ∀ m,
    X.p.proj (w + displacement D .neg i m) (X.obj.ρ y x) ∈
      Submodule.span k {X.obj.ρ (dp D .neg i m) x}) hr ?_ ?_ ?_ ?_).2
  · refine ⟨one_mem _,fun m => ?_⟩
    rw [map_one,Module.End.one_apply]
    have e := X.p.projectors.apply_of_mem (b := w) ⟨x,hx.proj⟩ (w + displacement D .neg i m)
    change X.p.proj _ x = _ at e
    rw [e]
    split
    · rename_i h
      have he := congrFun h i
      simp [displacement,D.diag] at he
      have : m = 0 := by omega
      subst m
      simp
    · exact Submodule.zero_mem _
  · rintro c y ⟨mem,hy⟩
    refine ⟨(rootPart D .neg).smul_mem mem c,fun m => ?_⟩
    rw [map_smul,LinearMap.smul_apply,map_smul]
    exact Submodule.smul_mem _ c (hy m)
  · rintro y z ⟨my,hy⟩ ⟨mz,hz⟩
    refine ⟨add_mem my mz,fun m => ?_⟩
    rw [map_add,LinearMap.add_apply,map_add]
    exact Submodule.add_mem _ (hy m) (hz m)
  · rintro j n y ⟨my,hy⟩
    refine ⟨mul_mem (dp_mem D .neg j n) my,fun m => ?_⟩
    by_cases hn : n = 0
    · rw [hn,dp_zero,one_mul]
      exact hy m
    rw [map_mul,Module.End.mul_apply,WeightModule.proj_dp]
    by_cases h : j = i ∧ n ≤ m
    · obtain ⟨rfl,le⟩ := h
      have e : w + displacement D .neg j m - displacement D .neg j n =
          w + displacement D .neg j (m-n) := by
        ext l
        simp [displacement,Int.ofNat_sub le]
        ring
      obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp (hy (m-n))
      rw [e,← hc',map_smul,← Module.End.mul_apply,← map_mul,dp_mul,Nat.add_sub_of_le le,
        map_smul,LinearMap.smul_apply,smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    · let ν := (m : ℤ) • (Pi.single i 1 : ι → ℤ) - (n : ℤ) • Pi.single j 1
      have hν : ¬ 0 ≤ ν := by
        intro hν
        have he := hν j
        by_cases hj : j = i
        · subst i
          simp [ν] at he
          exact h ⟨rfl,by omega⟩
        · simp [ν,hj] at he
          omega
      have e : w + displacement D .neg i m - displacement D .neg j n =
          w - (C).toWeight ν := by
        rw [neg_shift,neg_shift,show ν = _ from rfl,CartanDatum.toWeight_sub]
        abel
      rw [e,hx.proj_negative_of_not_nonneg hc my ν hν,map_zero]
      exact Submodule.zero_mem _

variable [Simple X]
include hx hf

/-- Every weight differs from the top by a sum of lowering displacements. -/
theorem degree_below (j : X.Index) :
    ∃ n : ι → ℕ, X.p.degree j = w + ∑ i, displacement D .neg i (n i) := by
  obtain ⟨r,hr⟩ := X.cyclic hx.proj hx.ne_zero (X.p.basis j)
  obtain ⟨f,hf',e⟩ := hx.toBoundedHighest.negative_action D a hf r
  obtain ⟨ν,hν,b⟩ := below_of_proj hx.proj hf' (X.p.degree j) (by
    rw [e,hr,WeightBasis.proj_basis,ite_eq_left rfl]
    exact X.p.basis.ne_zero j)
  refine ⟨fun i => (ν i).toNat,?_⟩
  rw [b,sub_eq_add_neg,CartanDatum.toWeight,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ext l
  simp [displacement,CartanDatum.simpleRoot,Int.toNat_of_nonneg (hν i)]

include hc in
theorem proj_top_mem (v : X.obj.V) : X.p.proj w v ∈ Submodule.span k {x} := by
  obtain ⟨r,hr⟩ := X.cyclic hx.proj hx.ne_zero v
  obtain ⟨f,hf',e⟩ := hx.toBoundedHighest.negative_action D a hf r
  rw [← hr,← e]
  cases isEmpty_or_nonempty ι with
  | inr h =>
    obtain ⟨i⟩ := h
    have u := hx.string hc hf' i 0
    simpa [show displacement D .neg i 0 = 0 by ext; simp [displacement]] using u
  | inl h =>
    refine rootPart_induction D .neg (P := fun y =>
      X.p.proj w (X.obj.ρ y x) ∈ Submodule.span k {x}) hf' ?_ ?_ ?_ ?_
    · simp [hx.proj]
    · intro c y hy
      rw [map_smul,LinearMap.smul_apply,map_smul]
      exact Submodule.smul_mem _ c hy
    · intro y z hy hz
      rw [map_add,LinearMap.add_apply,map_add]
      exact Submodule.add_mem _ hy hz
    · intro i
      exact isEmptyElim i

include hc in
theorem proj_dp_top {l : ℕ} (h : ∀ i, a i < l) (s : Half) (i : ι) (v : X.obj.V) :
    X.p.proj w (X.obj.ρ (dp D s i l) v) = 0 := by
  obtain ⟨r,hr⟩ := X.cyclic hx.proj hx.ne_zero v
  obtain ⟨f,hf',e⟩ := hx.toBoundedHighest.negative_action D a hf r
  rw [← hr,← e,WeightModule.proj_dp]
  cases s with
  | pos =>
    have hu := hx.string hc hf' i l
    rw [hx.lower i l (h i),Submodule.span_zero_singleton,Submodule.mem_bot] at hu
    rw [show w - displacement D .pos i l = w + displacement D .neg i l by
      ext j; simp [displacement];ring,hu,map_zero]
  | neg =>
    rw [neg_shift,← CartanDatum.toWeight_neg,
      hx.proj_negative_of_not_nonneg hc hf' _ ?_,map_zero]
    intro he
    have hh := he i
    simp at hh
    have := h i
    omega

end CatLib.QuantumGroup.Lusztig.GradedHighest
