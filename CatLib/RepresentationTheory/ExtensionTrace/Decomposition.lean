/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:24:25 +08:00
-/
module

public import CatLib.RepresentationTheory.ExtensionTrace.Trace

/-! # Splitting symmetric forms of Loewy length two by extension traces -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionTrace
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k A I : Type*} [Field k] [Ring A] [Algebra k A] [Fintype I]
    {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, A →ₐ[k] End k (V i))

structure Lifts where
  block (i : I) : Block (ρ i)
  disjoint {i j : I} (h : i ≠ j) (t) : ρ i ((block j).lift t) = 0
  total : 1 - ∑ i, (block i).lift 1 ∈ Ring.jacobson A

namespace Lifts
variable {ρ} (s : Lifts ρ)

include s in
theorem mem (y : first k A) (z : (∀ i, classes (ρ i))) :
    y.val + ∑ i, trace (ρ i) (z i) ∈ second k A :=
  (second k A).add_mem
    ⟨y.property.1,fun x hx => y.property.2 x (Ideal.mul_le_right hx)⟩
    ((second k A).sum_mem fun i _ => (s.block i).trace_mem (z i))

def assemble (s : Lifts ρ) : (↥(first k A) × (∀ i, classes (ρ i))) →ₗ[k] second k A where
  toFun x := ⟨_,s.mem x.1 x.2⟩
  map_add' x y := by
    apply Subtype.ext
    change (x.1.val + y.1.val) + ∑ i, trace (ρ i) (x.2 i + y.2 i) =
      (x.1.val + ∑ i, trace (ρ i) (x.2 i)) + (y.1.val + ∑ i, trace (ρ i) (y.2 i))
    simp only [map_add,Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    apply Subtype.ext
    change a • x.1.val + ∑ i, trace (ρ i) (a • x.2 i) =
      a • (x.1.val + ∑ i, trace (ρ i) (x.2 i))
    simp only [smul_add,map_smul,Finset.smul_sum]

variable [∀ i, FiniteDimensional k (V i)] [∀ i, Nontrivial (V i)]

theorem injective : Function.Injective s.assemble := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨y,z⟩ h
  have e : y.val + ∑ i, trace (ρ i) (z i) = 0 := congrArg Subtype.val h
  have p : z = 0 := by
    funext i
    apply (s.block i).zero_of_trace
    intro x hx t
    have c := LinearMap.congr_fun e (x * (s.block i).lift t)
    rw [LinearMap.add_apply,y.property.2 _ (Ideal.mul_mem_right _ _ hx),zero_add,
      LinearMap.sum_apply,Finset.sum_eq_single i] at c
    · exact c
    · intro j _ ne
      exact square_zero _ _ ((s.block j).kill x hx) (s.disjoint ne t)
    · simp
  subst z
  simp only [Pi.zero_apply,map_zero,Finset.sum_const_zero,add_zero] at e
  exact Prod.ext (Subtype.ext e) rfl

theorem surjective : Function.Surjective s.assemble := by
  intro φ
  choose u hu using fun i => exists_ne (0 : V i)
  choose l hl using fun i => Module.Projective.exists_dual_eq_one k (hu i)
  let z : (∀ i, classes (ρ i)) := fun i => ExtensionTrace.mk (ρ i) ((s.block i).derive (u i) (l i) φ)
  let t := ∑ i, trace (ρ i) (z i)
  have ht : t ∈ second k A := (second k A).sum_mem fun i _ => (s.block i).trace_mem _
  have hy : φ.val - t ∈ first k A := by
    refine ⟨fun a b => by rw [LinearMap.sub_apply,LinearMap.sub_apply,φ.property.1,ht.1],?_⟩
    intro x hx
    have c := φ.property.2 _ (Ideal.mul_mem_mul hx s.total)
    rw [mul_sub,mul_one,map_sub,sub_eq_zero,Finset.mul_sum,map_sum] at c
    rw [LinearMap.sub_apply,sub_eq_zero,c]
    unfold t
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      ((s.block i).trace_derive (u i) (l i) (hl i) φ x hx).symm
  exact ⟨(⟨_,hy⟩,z),Subtype.ext (sub_add_cancel φ.val t)⟩

/-- Theorem 6.11. The resulting linear equivalence acts by adding
the first-layer form to the traces of the given extension classes. -/
def decomposition (s : Lifts ρ) : (↥(first k A) × (∀ i, classes (ρ i))) ≃ₗ[k] second k A :=
  LinearEquiv.ofBijective s.assemble ⟨s.injective,s.surjective⟩

theorem decomposition_apply (y : first k A) (z : (∀ i, classes (ρ i))) :
    (s.decomposition (y,z)).val = y.val + ∑ i, trace (ρ i) (z i) := rfl

end Lifts
end CatLib.ExtensionTrace
