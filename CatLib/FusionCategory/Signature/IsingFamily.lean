/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:48:03 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Separation
public import CatLib.FusionCategory.Signature.WittCharge
public import CatLib.FusionCategory.Fermionic.BaseChange
public import Mathlib.Algebra.Group.Subgroup.Finsupp

/-! # Independent signatures of square roots of Ising generators -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open Fermionic Witt
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {ι : Type*} {x : ι → WittGroup ℂ}
local notation "J" => Witt.classOf Ising.model

/-- A system of square roots with independently detectable signatures. -/
structure IsingFamily (x : ι → WittGroup ℂ) : Prop where
  square : ∀ i, ∃ b : ℕ, Odd b ∧ 2 • x i = b • (J)
  test : ∀ i (s : Finset ι), ∃ σ : ℂ ≃+* ℂ, fp σ (x i) ≠ 0 ∧
    ∀ j ∈ s, j ≠ i → fp σ (x j) = 0

def signatureMap : WittGroup ℂ →+ ((ℂ ≃+* ℂ) → Signs) :=
  AddMonoidHom.pi fp

theorem signs_two (y : Signs) : (2:ℕ) • y = 0 := by
  change Additive.ofMul (y.toMul ^ (2:ℕ)) = Additive.ofMul (1:ℤˣ)
  rcases Int.units_eq_one_or y.toMul with h|h <;> simp [h]

theorem even_of_zero {y : Signs} (ne : y ≠ 0) {m : ℤ} (e : m • y = 0) : Even m := by
  have v : (2:ℤ) • y = 0 := by exact_mod_cast signs_two y
  have u := Int.emod_add_mul_ediv m 2
  rw [← u,add_smul,mul_comm (2:ℤ),mul_smul,v,smul_zero,add_zero] at e
  rw [Int.even_iff]
  by_contra h
  rw [show m%2 = 1 by omega,one_smul] at e
  contradiction

namespace IsingFamily
variable (h : IsingFamily x)
include h

theorem subfamily {κ : Type*} {u : κ → ι} (inj : Function.Injective u) :
    IsingFamily (x ∘ u) where
  square i := h.square (u i)
  test i s := by
    obtain ⟨σ,f,g⟩ := h.test (u i) (s.image u)
    exact ⟨σ,f,fun j hj d => g (u j) (Finset.mem_image_of_mem u hj) (inj.ne d)⟩

theorem order (i : ι) : addOrderOf (x i) = 32 := by
  obtain ⟨b,o,e⟩ := h.square i
  exact root_order o e

theorem ising_mem (i : ι) : (J) ∈ AddSubgroup.zmultiples (x i) := by
  obtain ⟨b,o,e⟩ := h.square i
  rw [← odd_inverse o,← e]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _) _

theorem independent (s : Finset ι) (m : ι → ℤ)
    (rel : ∀ σ, ∑ j ∈ s, m j • fp σ (x j) = 0) : ∀ i ∈ s, Even (m i) := by
  intro i hi
  obtain ⟨σ,u,v⟩ := h.test i s
  have e := rel σ
  rw [Finset.sum_eq_single_of_mem i hi (fun j hj d => by rw [v _ hj d,smul_zero])] at e
  exact even_of_zero u e

theorem super_independent (s : Finset ι) (m : ι → ℤ)
    (rel : ∑ j ∈ s, m j • SuperWitt.baseChange ℂ (x j) = 0) :
    ∀ i ∈ s, Even (m i) := by
  apply h.independent
  intro σ
  have e := congrArg (superFP σ) rel
  have eq (y : WittGroup ℂ) : superFP σ (SuperWitt.baseChange ℂ y) = fp σ y :=
    DFunLike.congr_fun (superFP_baseChange σ) y
  simpa only [map_sum,map_zsmul,eq,map_zero] using e

theorem kernel [Nonempty ι] :
    AddSubgroup.closure (Set.range x) ⊓ signatureMap.ker = AddSubgroup.zmultiples (J) := by
  let i := Classical.arbitrary ι
  apply le_antisymm
  · rintro y ⟨hy,hk⟩
    obtain ⟨f,rfl⟩ := AddSubgroup.exists_finsupp_of_mem_closure_range x y hy
    have v := h.independent f.support f (by
      intro σ
      have a := congrFun (AddMonoidHom.mem_ker.mp hk) σ
      change fp σ (∑ j ∈ f.support, f j • x j) = 0 at a
      simpa only [map_sum,map_zsmul] using a)
    apply AddSubgroup.sum_mem
    intro j hj
    obtain ⟨b,_,e⟩ := h.square j
    obtain ⟨a,ha⟩ := v j hj
    change f j • x j ∈ AddSubgroup.zmultiples (J)
    rw [ha,← two_mul,mul_comm,mul_smul,show (2:ℤ) • x j = (2:ℕ) • x j from natCast_zsmul _ _,e]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _) _
  rw [AddSubgroup.zmultiples_le]
  refine ⟨(AddSubgroup.zmultiples_le.mpr
    (AddSubgroup.subset_closure (Set.mem_range_self i))) (h.ising_mem i),?_⟩
  change signatureMap (J) = 0
  funext σ
  obtain ⟨b,o,e⟩ := h.square i
  change fp σ (J) = 0
  rw [← odd_inverse o,← e,map_nsmul,map_nsmul,signs_two,smul_zero]

omit h in
theorem charge_ising_zero (u : unitary) (c : charge u = 0)
    (m : u.val ∈ AddSubgroup.zmultiples (J)) : u = 0 := by
  have aux (v : unitary) (n : ℕ) (e : n • (J) = v.val) (d : charge v = 0) : v = 0 := by
    obtain ⟨Y,f,g⟩ := representatives n
    let := SimpleClass.fintype ℂ Y.C
    obtain ⟨r,p,z⟩ := f.ribbon
    have q := charge_eq (X:=Y) (x:=v) p (g.trans e)
    rw [d,z] at q
    have one : Ising.ζ^n = 1 := q.symm
    rw [one] at f
    exact Subtype.ext ((g.trans e).symm.trans f.class_zero)
  obtain ⟨a,e⟩ := AddSubgroup.mem_zmultiples_iff.mp m
  cases a with
  | ofNat n => exact aux _ n (by simpa using e) c
  | negSucc n =>
    have d := aux (-u) (n+1) (by
      change ((-↑(n+1:ℕ)):ℤ) • (J) = _ at e
      rw [neg_smul,natCast_zsmul] at e
      exact neg_eq_iff_eq_neg.mp e) (by simp [c])
    simpa using d

theorem faithful [Nonempty ι] :
    Set.InjOn psi {u : unitary | u.val ∈ AddSubgroup.closure (Set.range x)} := by
  intro u hu v hv e
  rw [psi_eq_iff] at e
  apply sub_eq_zero.mp
  apply charge_ising_zero _ (by rw [map_sub,e.1,sub_self])
  rw [← h.kernel]
  refine ⟨AddSubgroup.sub_mem _ hu hv,?_⟩
  change signatureMap (u.val-v.val) = 0
  funext σ
  exact (map_sub (fp σ) _ _).trans (sub_eq_zero.mpr (e.2 σ))

end IsingFamily
end CatLib.Signature
