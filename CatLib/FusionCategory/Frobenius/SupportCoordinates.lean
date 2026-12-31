/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:57:22 +08:00
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.Data.Set.Finite.Lattice

/-! # A finite set of coordinates for a family of subspaces

Take vectors of minimal support with a prescribed coordinate equal
to one. A scalar map preserving the equations of the subspace and
fixing zero and one fixes each such vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I K : Type} [Field K] {U : Submodule K (I → K)}

def Preserves (U : Submodule K (I → K)) (f : K → K) : Prop :=
  ∀ x ∈ U, (fun i => f (x i)) ∈ U

structure Normalized (U : Submodule K (I → K)) (i : I) (x : I → K) : Prop where
  mem : x ∈ U
  one : x i = 1
  unique : ∀ y ∈ U, y i = 1 → support y ⊆ support x → y = x

theorem Normalized.fixed {x : I → K} {i : I} (n : Normalized U i x) {f : K → K}
    (h : Preserves U f) (z : f 0 = 0) (u : f 1 = 1) (j : I) : f (x j) = x j := by
  refine congrFun (n.unique _ (h _ n.mem) (by rw [n.one,u]) ?_) j
  intro k e a
  exact e ((congrArg f a).trans z)

variable [Finite I]

theorem finite_normalized (U : Submodule K (I → K)) (i : I) :
    {x | Normalized U i x}.Finite := by
  apply Set.finite_coe_iff.mpr
  apply Finite.of_injective (fun x : {x | Normalized U i x} => support x.val)
  intro x y e
  exact Subtype.ext (y.property.unique _ x.property.mem x.property.one e.le)

theorem extract {x : I → K} (hx : x ∈ U) {i : I} (ne : x i ≠ 0) :
    ∃ y, Normalized U i y ∧ support y ⊆ support x := by
  let T := {y : I → K | y ∈ U ∧ y i = 1 ∧ support y ⊆ support x}
  have n : T.Nonempty := by
    refine ⟨(x i)⁻¹ • x, U.smul_mem _ hx, inv_mul_cancel₀ ne,?_⟩
    intro j h z
    exact h (by rw [Pi.smul_apply,z,smul_zero])
  obtain ⟨s,⟨y,⟨m,u,v⟩,rfl⟩,minimal⟩ :=
    (Set.toFinite (support '' T)).exists_minimal (n.image _)
  refine ⟨y,⟨m,u,?_⟩,v⟩
  intro z hz eq sub
  by_contra h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have a : y j ≠ 0 := by
    intro e
    exact (sub (show j ∈ support z from fun f => hj (f.trans e.symm))) e
  let b := y j / (y j - z j)
  let w := y + b • (z-y)
  have wt : w ∈ T := by
    refine ⟨U.add_mem m (U.smul_mem _ (U.sub_mem hz m)),?_,?_⟩
    · simp [w,u,eq]
    intro k h g
    have e : y k = 0 := Classical.byContradiction fun e => v e g
    have f : z k = 0 := Classical.byContradiction fun f => sub f e
    exact h (by simp [w,e,f])
  have small : support w ⊆ support y := by
    intro k h e
    have f : z k = 0 := Classical.byContradiction fun f => sub f e
    exact h (by simp [w,e,f])
  have wj : w j = 0 := by
    simp only [w,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,b]
    field_simp [sub_ne_zero.mpr (Ne.symm hj)]
    ring
  exact minimal ⟨w,wt,rfl⟩ small (show j ∈ support y from a) wj

/-- Linearity over the normalized coordinates suffices. -/
theorem preserves_of_normalized {f : K →+ K}
    (h : ∀ i x, Normalized U i x → ∀ j a, f (a * x j) = f a * x j) :
    Preserves U f := by
  intro x hx
  by_contra bad
  let S := {z : I → K | z ∈ U ∧ (fun i => f (z i)) ∉ U}
  have e : S.Nonempty := ⟨x,hx,bad⟩
  obtain ⟨s,⟨z,⟨hz,bz⟩,rfl⟩,m⟩ := (Set.toFinite (support '' S)).exists_minimal (e.image _)
  have z0 : z ≠ 0 := by
    intro h0
    simp [h0,show (fun _ : I => (0 : K)) = 0 from rfl] at bz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp z0
  obtain ⟨y,n,sub⟩ := extract hz hi
  let w := z - z i • y
  have hw : (fun j => f (w j)) ∈ U := by
    by_contra b
    have l : support w ⊆ support z := by
      intro j a g
      have q : y j = 0 := Classical.byContradiction fun q => sub q g
      exact a (by simp [w,g,q])
    exact m ⟨w,⟨U.sub_mem hz (U.smul_mem _ n.mem),b⟩,rfl⟩ l
      (show i ∈ support z from hi) (by simp [w,n.one])
  apply bz
  have eq : (fun j => f (z j)) = (fun j => f (w j)) + f (z i) • y := by
    ext j
    simp only [w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,
      h i y n,sub_add_cancel]
  rw [eq]
  exact U.add_mem hw (U.smul_mem _ n.mem)

variable {D : Type}

def entries (U : D → Submodule K (I → K)) : Set K :=
  ⋃ d, ⋃ i, ⋃ j, (fun x : I → K => x j) '' {x | Normalized (U d) i x}

omit [Finite I] in
theorem mem_entries {U : D → Submodule K (I → K)} {d : D} {i : I} {x : I → K}
    (n : Normalized (U d) i x) (j : I) : x j ∈ entries U :=
  mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,x,n,rfl⟩⟩⟩

theorem finite_entries (U : D → Submodule K (I → K)) [Finite D] : (entries U).Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    (finite_normalized _ _).image _

omit [Finite I] in
theorem fixes_entries {U : D → Submodule K (I → K)} {f : K → K} (h : ∀ d, Preserves (U d) f)
    (z : f 0 = 0) (u : f 1 = 1) : ∀ a ∈ entries U, f a = a := by
  intro a e
  obtain ⟨d,e⟩ := mem_iUnion.mp e
  obtain ⟨i,e⟩ := mem_iUnion.mp e
  obtain ⟨j,x,n,rfl⟩ := mem_iUnion.mp e
  exact Normalized.fixed n (h d) z u _

end CatLib.Frobenius.External.Companion.Evaluation
