/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:10:30 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFGraph
public import CatLib.Modular.WZW.AlcoveCharacter

/-! # Simplicity of the specialized 26-dimensional F₄ representation

Projecting to any occupied nonzero weight gives a vertex line. At
weight zero the two short raising maps have determinant `[3]` and
therefore send some component to a vertex line as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open CategoryTheory DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.F4Vector
open WeightModule Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (k : ℕ)
local notation "D" => DynkinType.quantumDatum F₄ k
local notation "M" => F4Short.module26 k
local notation "B" => graph.basis (D) valid
local notation "δ" => graph.two (D)

theorem label_unique : ∀ i j : Fin 26, label i ≠ 0 → label j = label i → j = i := by
  decide +kernel

private theorem graph_repr (x : (M).obj.V) (a : Fin 4 → ℤ) (i : Fin 26) :
    (B).repr ((M).p.proj a x) i = if label i = a then (B).repr x i else 0 :=
  by
    refine ((M).p.proj_repr a x i).trans ?_
    by_cases h : label i = a
    · rw [ite_eq_left (show (M).p.degree i = a from h),ite_eq_left h]
      rfl
    rw [ite_eq_right (show (M).p.degree i ≠ a from h),ite_eq_right h]

private theorem isolate (x : (M).obj.V) (a : Fin 26) (h : label a ≠ 0) :
    (M).p.proj (label a) x = (B).repr x a • (B) a := by
  apply (B).ext_elem
  intro i
  rw [graph_repr,map_smul,Finsupp.smul_apply,Basis.repr_self]
  by_cases hi : i = a
  · subst i
    simp
  rw [ite_eq_right (fun he => hi (label_unique a i h he)),Finsupp.single_eq_of_ne hi,smul_zero]

theorem zero_span (x : (M).obj.V) :
    (M).p.proj 0 x = (B).repr x 12 • (B) 12 + (B).repr x 13 • (B) 13 := by
  apply (B).ext_elem
  intro i
  rw [graph_repr]
  simp only [zero_vertices]
  by_cases h : i = 12
  · subst i
    simp
  by_cases g : i = 13
  · subst i
    simp
  simp [h,g]

variable (S : GradedSubmodule (F4Short.module26 k))

private theorem zero_generates (u v : ℂ)
    (h : u • (B) 12 + v • (B) 13 ∈ S.space) (hn : u ≠ 0 ∨ v ≠ 0) : S.space = ⊤ := by
  by_cases h₂ : u * (δ) + v = 0
  · have h₃ : u + v * (δ) ≠ 0 := by
      intro hz
      have e : u * ((δ) * (δ) - 1) = 0 := by linear_combination (δ) * h₂ - hz
      have hu := (mul_eq_zero.mp e).resolve_right (determinant_ne k)
      rw [hu,zero_mul,zero_add] at h₂
      exact hn.elim (· hu) (· h₂)
    apply graph_top k S (a := 10)
    apply (S.space.smul_mem_iff h₃).mp
    have e := S.action (dp (D) .pos 3 1) (u • (B) 12 + v • (B) 13) h
    rw [map_add,map_smul,map_smul,
      graph_action k (show arrow .pos 3 12 = some (10,0) by rfl),
      graph_action k (show arrow .pos 3 13 = some (10,1) by rfl),
      pow_zero,pow_one,one_smul,smul_smul,← add_smul] at e
    exact e
  apply graph_top k S (a := 11)
  apply (S.space.smul_mem_iff h₂).mp
  have e := S.action (dp (D) .pos 2 1) (u • (B) 12 + v • (B) 13) h
  rw [map_add,map_smul,map_smul,
    graph_action k (show arrow .pos 2 12 = some (11,1) by rfl),
    graph_action k (show arrow .pos 2 13 = some (11,0) by rfl),
    pow_zero,pow_one,one_smul,smul_smul,← add_smul] at e
  exact e

instance graph_simple : Simple (M) := by
  apply (simple_iff_submodules (M) (0 : Fin 26)).mpr
  intro P x hx hn
  obtain ⟨i,hi⟩ : ∃ i, (B).repr x i ≠ 0 := by
    by_contra! h
    exact hn ((B).ext_elem fun i => by rw [h,map_zero,Finsupp.zero_apply])
  by_cases h : label i = 0
  · have he := P.graded 0 x hx
    rw [zero_span] at he
    apply zero_generates k P _ _ he
    rcases (zero_vertices i).mp h with rfl | rfl
    · exact Or.inl hi
    · exact Or.inr hi
  apply graph_top k P (a := i)
  apply (P.space.smul_mem_iff hi).mp
  rw [← isolate k x i h]
  exact P.graded _ _ hx

variable {k}

def vectorIso (hk : 1 ≤ k) : (vector hk).alcoveModule ≅ (M) :=
  (vector hk).simpleIso (vector hk).realizable (X := M) (F4Short.highest k)

end CatLib.WZW.TypeF
