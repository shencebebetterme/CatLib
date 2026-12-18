/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:12:24 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.SimpleCoherence

/-! # Comparing two multiplicity-free decompositions of a tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.ChannelComparison
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Category Limits

/-- A trivalent basis, padded by zero at forbidden channels. -/
structure Basis {I : Type} [Fintype I] {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] (N : I → I → I → Bool) (V : I → C) where
  inc : ∀ i j a, V a ⟶ V i ⊗ V j
  proj : ∀ i j a, V i ⊗ V j ⟶ V a
  off : ∀ i j a b, a ≠ b → inc i j a ≫ proj i j b = 0
  on : ∀ i j a, N i j a → inc i j a ≫ proj i j a = 𝟙 _
  zero : ∀ i j a, ¬ N i j a → inc i j a = 0
  total : ∀ i j, ∑ a, proj i j a ≫ inc i j a = 𝟙 _

namespace Basis

variable {k I : Type} [Field k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C]
    [Category.{0} D] [FusionCategory k D]
    {V : I → C} {W : I → D}

variable [Fintype I] {N : I → I → I → Bool}
    (P : Basis N V) (Q : Basis N W)
    (F : C ⥤ D) [F.Additive] (e : ∀ i, W i ≅ F.obj (V i))

include P in
theorem ext (i j : I) {Y : C} {f g : V i ⊗ V j ⟶ Y}
    (h : ∀ a, P.inc i j a ≫ f = P.inc i j a ≫ g) : f = g := by
  rw [← id_comp f,← id_comp g,← P.total i j]
  simp only [Preadditive.sum_comp,assoc,h]

include P in
theorem map_ext (i j : I) {Y : D} {f g : F.obj (V i ⊗ V j) ⟶ Y}
    (h : ∀ a, F.map (P.inc i j a) ≫ f = F.map (P.inc i j a) ≫ g) : f = g := by
  rw [← id_comp f,← id_comp g,← F.map_id,← P.total i j]
  simp only [F.map_sum,F.map_comp,Preadditive.sum_comp,assoc,h]

def forward (i j : I) : W i ⊗ W j ⟶ F.obj (V i ⊗ V j) :=
  ∑ a, Q.proj i j a ≫ (e a).hom ≫ F.map (P.inc i j a)

def backward (i j : I) : F.obj (V i ⊗ V j) ⟶ W i ⊗ W j :=
  ∑ a, F.map (P.proj i j a) ≫ (e a).inv ≫ Q.inc i j a

@[reassoc] theorem inc_forward (i j a : I) :
    Q.inc i j a ≫ P.forward Q F e i j = (e a).hom ≫ F.map (P.inc i j a) := by
  by_cases h : N i j a
  · rw [forward,Preadditive.comp_sum,Finset.sum_eq_single a,← assoc,Q.on i j a h,id_comp]
    · intro b _ ne
      rw [← assoc,Q.off i j a b ne.symm,zero_comp]
    · simp
  · rw [Q.zero i j a h,P.zero i j a h,F.map_zero,zero_comp,comp_zero]

@[reassoc] theorem inc_backward (i j a : I) :
    F.map (P.inc i j a) ≫ P.backward Q F e i j = (e a).inv ≫ Q.inc i j a := by
  by_cases h : N i j a
  · rw [backward,Preadditive.comp_sum,Finset.sum_eq_single a,← assoc,← F.map_comp,
      P.on i j a h,F.map_id,id_comp]
    · intro b _ ne
      rw [← assoc,← F.map_comp,P.off i j a b ne.symm,F.map_zero,zero_comp]
    · simp
  · rw [Q.zero i j a h,P.zero i j a h,F.map_zero,zero_comp,comp_zero]

def comparison (i j : I) : W i ⊗ W j ≅ F.obj (V i ⊗ V j) where
  hom := P.forward Q F e i j
  inv := P.backward Q F e i j
  hom_inv_id := by
    apply Q.ext i j
    intro a
    rw [inc_forward_assoc,inc_backward,Iso.hom_inv_id_assoc,comp_id]
  inv_hom_id := by
    apply P.map_ext F i j
    intro a
    rw [inc_backward_assoc,inc_forward,Iso.inv_hom_id_assoc,comp_id]

include Q in
theorem right_ext (i j l : I) {Y : D} {f g : W i ⊗ W j ⊗ W l ⟶ Y}
    (h : ∀ a b, Q.inc i a b ≫ W i ◁ Q.inc j l a ≫ f =
      Q.inc i a b ≫ W i ◁ Q.inc j l a ≫ g) : f = g := by
  have t (a : I) := Q.ext i a (h a)
  rw [← id_comp f,← id_comp g,← whiskerLeft_id,← Q.total j l]
  simp only [whiskerLeft_sum,whiskerLeft_comp,Preadditive.sum_comp,assoc,t]

variable [IsAlgClosed k] [F.Linear k] (v : Labels V)

include v P Q F e in
theorem tensorator :
    ∃ μ : curriedTensorPre F ≅ curriedTensorPost F,
      ∀ i j a, Q.inc i j a ≫ ((e i).hom ⊗ₘ (e j).hom) ≫ (μ.hom.app (V i)).app (V j) =
        (e a).hom ≫ F.map (P.inc i j a) := by
  obtain ⟨μ,h⟩ := v.extend F fun i j =>
    (e i ⊗ᵢ e j).symm ≪≫ P.comparison Q F e i j
  refine ⟨μ,fun i j a => ?_⟩
  rw [h]
  simpa [comparison] using P.inc_forward Q F e i j a

end Basis

end CatLib.ChannelComparison
