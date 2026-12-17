/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:21:12 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MatrixDescent.Columns

/-! # Simultaneous descent of arbitrary diagrams of tensor structure maps

The diagrams can have infinitely many objects and arrows, and the
base field may be countable. No tensor generator or cardinal bound
is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixDescent

open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {d : ι → ℕ} {K L : Type*} [Field K] [Field L]

theorem Slot.matrix_congr [DecidableEq ι] (s : Slot ι) {f g : Frames d K}
    (h : ∀ i ∈ s.support, f i = g i) : s.matrix f = s.matrix g := by
  cases s with
  | unit => rfl
  | single i => exact congrArg Units.val (h i (Finset.mem_singleton_self _))
  | pair i j =>
    rw [Slot.matrix,Slot.matrix,h i (Finset.mem_insert_self _ _),
      h j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]

/-- If the diagram contains all columns of a family of bases, all
comparisons must coincide there. This gives a global comparison. -/
theorem global_transition (σ τ : K →+* L) (S : Set (Arrow d K)) (h : Consistent σ τ S)
    (f : Frames d K) (hf : ∀ x j, column x (f x) j ∈ S) :
    ∀ a ∈ S, a.Intertwines σ τ (transition σ τ f) := by
  classical
  intro a ha
  let B := ⋃ x ∈ (↑a.support : Set ι), Set.range (column x (f x))
  have fin : (insert a B).Finite :=
    (a.support.finite_toSet.biUnion fun _ _ => Set.finite_range _).insert _
  have sub : insert a B ⊆ S := by
    apply Set.insert_subset ha
    intro b hb
    obtain ⟨x,hb⟩ := Set.mem_iUnion.mp hb
    obtain ⟨_,j,rfl⟩ := Set.mem_iUnion.mp hb
    exact hf x j
  obtain ⟨g,hg⟩ := h fin.toFinset (fin.coe_toFinset.symm ▸ sub)
  have e (x : ι) (hx : x ∈ a.support) : g x = transition σ τ f x := by
    apply (column_iff σ τ x (f x) g).mp
    intro j
    exact hg _ (fin.mem_toFinset.mpr (Or.inr (Set.mem_iUnion.mpr
      ⟨x,Set.mem_iUnion.mpr ⟨hx,⟨j,rfl⟩⟩⟩)))
  have w := hg a (fin.mem_toFinset.mpr (Set.mem_insert _ _))
  unfold Arrow.Intertwines at *
  rwa [a.cod.matrix_congr (fun i hi => e i (Finset.mem_union_right _ hi)),
    a.dom.matrix_congr (fun i hi => e i (Finset.mem_union_left _ hi))] at w

variable {k : Type*} [Field k] [Algebra k K] [Algebra k L] [IsAlgClosed k] [IsAlgClosed K]
    [IsAlgClosed L] (σ τ : K →ₐ[k] L)
    (inj : Function.Injective (Algebra.TensorProduct.lift σ τ (fun _ _ => Commute.all _ _)))

include inj

/-- Simultaneously descend every arrow of the diagram to the ground
field by one choice of bases for the objects. -/
theorem exists_ground_frames (S : Set (Arrow d K))
    (h : Consistent σ.toRingHom τ.toRingHom S) :
    ∃ f : Frames d K, ∀ a ∈ S, ∀ i j, ∃ b : k, a.change f i j = algebraMap k K b := by
  obtain ⟨T,sub,hm⟩ := maximal_diagram σ.toRingHom τ.toRingHom S h
  obtain ⟨f,hf⟩ := maximal_frames σ τ inj T hm
  refine ⟨f,fun a ha i j => ground_of_eq σ τ inj _ ?_⟩
  have w := global_transition σ.toRingHom τ.toRingHom T hm.1 f hf a (sub ha)
  exact congrArg (fun A => A i j) ((intertwines_iff _ _ _ _).mp w)

end CatLib.Affine.MatrixDescent
