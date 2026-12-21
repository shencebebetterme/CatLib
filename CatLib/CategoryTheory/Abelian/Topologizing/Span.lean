/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:18:51 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Independence

/-! # Finite sums of maps through a family of subcategories -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

variable {ι : Type*} {P : ι → Topologizing M}

def Supported (P : ι → Topologizing M) (f : X ⟶ Y) : Prop :=
  ∃ (s : Finset ι) (u : ι → (X ⟶ Y)), (∀ i ∈ s, (P i).Through (u i)) ∧ ∑ i ∈ s, u i = f

def Span (P : ι → Topologizing M) : ObjectProperty M := fun X => Supported P (𝟙 X)

variable {f g : X ⟶ Y}

theorem Supported.zero : Supported P (0 : X ⟶ Y) :=
  ⟨∅,fun _ => 0,fun i _ => (P i).through_zero,Finset.sum_empty⟩

theorem Supported.single (i : ι) (h : (P i).Through f) : Supported P f :=
  ⟨{i},fun _ => f,by simpa using h,Finset.sum_singleton _ _⟩

theorem Span.single (i : ι) (h : (P i).obj X) : Span P X :=
  Supported.single i (through_id.mpr h)

theorem Supported.expand (s t : Finset ι) (h : s ⊆ t) (u : ι → (X ⟶ Y))
    (p : ∀ i ∈ s, (P i).Through (u i)) :
    ∃ v : ι → (X ⟶ Y), (∀ i ∈ t, (P i).Through (v i)) ∧ ∑ i ∈ t, v i = ∑ i ∈ s, u i := by
  classical
  let v (i : ι) := if i ∈ s then u i else 0
  refine ⟨v,fun i _ => ?_,?_⟩
  · unfold v
    split
    · exact p i ‹_›
    · exact (P i).through_zero
  · rw [← Finset.sum_subset h (f := v) (by intro i _ m; simp [v,m])]
    exact Finset.sum_congr rfl fun i m => by simp [v,m]

theorem Supported.add (h : Supported P f) (k : Supported P g) : Supported P (f + g) := by
  classical
  obtain ⟨s,u,p,rfl⟩ := h
  obtain ⟨t,v,q,rfl⟩ := k
  obtain ⟨a,c,e⟩ := expand s (s ∪ t) Finset.subset_union_left u p
  obtain ⟨b,d,w⟩ := expand t (s ∪ t) Finset.subset_union_right v q
  exact ⟨_,fun i => a i + b i,fun i m => (c i m).add (d i m),by rw [Finset.sum_add_distrib,e,w]⟩

theorem Supported.sum {κ : Type*} (s : Finset κ) (u : κ → (X ⟶ Y))
    (h : ∀ i ∈ s, Supported P (u i)) : Supported P (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Supported.pre (h : Supported P f) (a : Z ⟶ X) : Supported P (a ≫ f) := by
  obtain ⟨s,u,p,rfl⟩ := h
  exact ⟨s,fun i => a ≫ u i,fun i m => (p i m).pre a,(Preadditive.comp_sum ..).symm⟩

theorem Supported.comp (h : Supported P f) (a : Y ⟶ Z) : Supported P (f ≫ a) := by
  obtain ⟨s,u,p,rfl⟩ := h
  exact ⟨s,fun i => u i ≫ a,fun i m => (p i m).comp a,(Preadditive.sum_comp ..).symm⟩

theorem Span.through (h : Span P X) {W : M} (a : Y ⟶ X) (b : X ⟶ W) :
    Supported P (a ≫ b) := by
  simpa using ((Supported.pre h a).comp b)

theorem Span.biprod (h : Span P X) (k : Span P Y) : Span P (X ⊞ Y) := by
  unfold Span
  rw [← biprod.total]
  exact (h.through _ _).add (k.through _ _)

theorem Span.zero : Span P (0 : M) := by
  unfold Span
  rw [(isZero_zero M).eq_of_src (𝟙 _) 0]
  exact Supported.zero

end CatLib.Topologizing
