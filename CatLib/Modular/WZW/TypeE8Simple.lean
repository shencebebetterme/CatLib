/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:51:00 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Cartan
public import CatLib.Modular.WZW.TypeE8Linkage
public import CatLib.Modular.WZW.AlcoveCharacter

/-! # Simplicity of the specialized E₈ adjoint module

Every nonzero homogeneous component contains a root line or can
reach such a line via a raising operator. The zero-weight case uses
the invertibility of the quantum Cartan matrix at positive level.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector
open WeightModule Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (k : ℕ)
local notation "D" => DynkinType.quantumDatum E₈ k
local notation "M" => E8Adjoint.adjoint k
local notation "B" => graph.basis (D) valid
local notation "δ" => graph.two (D)

private theorem graph_repr (x : (M).obj.V) (a : Fin 8 → ℤ) (i : Fin 248) :
    (B).repr ((M).p.proj a x) i = if label i = a then (B).repr x i else 0 :=
  by
    refine ((M).p.proj_repr a x i).trans ?_
    by_cases h : label i = a
    · rw [ite_eq_left (show (M).p.degree i = a from h),ite_eq_left h]
      rfl
    rw [ite_eq_right (show (M).p.degree i ≠ a from h),ite_eq_right h]

private theorem isolate (x : (M).obj.V) (a : Fin 248) (h : label a ≠ 0) :
    (M).p.proj (label a) x = (B).repr x a • (B) a := by
  apply (B).ext_elem
  intro i
  rw [graph_repr,map_smul,Finsupp.smul_apply,Basis.repr_self]
  by_cases hi : i = a
  · subst i
    simp
  rw [ite_eq_right (fun he => hi (label_unique a i h he)),Finsupp.single_eq_of_ne hi,smul_zero]

theorem zero_span (x : (M).obj.V) :
    (M).p.proj 0 x = zeroVector k (fun j => (B).repr x (zeroVertex j)) := by
  apply (B).ext_elem
  intro i
  rw [graph_repr,zeroVector,map_sum,Finsupp.finsetSum_apply]
  by_cases h : label i = 0
  · rw [ite_eq_left h]
    obtain ⟨j,rfl⟩ := (zero_vertices i).mp h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    intro m _ hm
    have ne : zeroVertex j ≠ zeroVertex m := fun he => hm (zero_injective he.symm)
    rw [map_smul,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_eq_of_ne ne,smul_zero]
  rw [ite_eq_right h]
  symm
  apply Finset.sum_eq_zero
  intro j _
  have ne : i ≠ zeroVertex j := fun he => h (he.symm ▸ zero_label j)
  rw [map_smul,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_eq_of_ne ne,smul_zero]

private theorem zero_generates (hk : 1 ≤ k) (S : GradedSubmodule (E8Adjoint.adjoint k))
    (u : Fin 8 → ℂ) (h : zeroVector k u ∈ S.space) (hn : u ≠ 0) : S.space = ⊤ := by
  have hδ : (δ) ≠ 0 := E8Adjoint.two_ne k _
  obtain ⟨i,hi⟩ : ∃ i, output (δ) u i ≠ 0 := by
    by_contra! h
    exact hn (output_zero _ hδ (determinant_ne k hk) u h)
  apply graph_top k S (a := simple i)
  apply (S.space.smul_mem_iff hi).mp
  rw [← zero_raise]
  exact S.action _ _ h

theorem graph_simple (hk : 1 ≤ k) : Simple (M) := by
  apply (simple_iff_submodules (M) (0 : Fin 248)).mpr
  intro P x hx hn
  obtain ⟨i,hi⟩ : ∃ i, (B).repr x i ≠ 0 := by
    by_contra! h
    exact hn ((B).ext_elem fun i => by rw [h,map_zero,Finsupp.zero_apply])
  by_cases h : label i = 0
  · have he := P.graded 0 x hx
    rw [zero_span] at he
    apply zero_generates k hk P _ he
    obtain ⟨j,rfl⟩ := (zero_vertices i).mp h
    exact fun e => hi (congrFun e j)
  apply graph_top k P (a := i)
  apply (P.space.smul_mem_iff hi).mp
  rw [← isolate k x i h]
  exact P.graded _ _ hx

variable {k}

def adjointIso (hk : 2 ≤ k) : (adjoint hk).alcoveModule ≅ (M) := by
  letI := graph_simple k (by omega)
  have h : GradedHighest (adjoint hk).val (M) ((B) 0) := by
    rw [adjoint_val]
    exact E8Adjoint.highest k
  exact (adjoint hk).simpleIso (adjoint hk).realizable (X := M) h

end CatLib.WZW.TypeE8
