/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:54:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightRigid
public import CatLib.HopfAlgebra.Quantum.HighestQuotient

/-! # Simple constituents containing a highest vector

Given a nonzero homogeneous vector obeying the bounded highest relations,
one of the simple constituents of the module contains such a vector.
The proof tracks a vector down a composition series using exactness of
the fiber functor. Taking tensor products adds the labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory Module
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι : Type u} [Field k] [CharZero k] {D : Datum k ι} {a b : ι → ℕ}
variable {X Y : WeightModule D}

/-- A highest vector with its actual integral degree specified. -/
structure GradedHighest (a : ι → ℕ) (X : WeightModule D) (x : X.obj.V) : Prop extends
    BoundedHighest D a X.obj x where
  ne_zero : x ≠ 0
  proj : X.p.proj (fun i => (a i : ℤ)) x = x

namespace GradedHighest
variable {x : X.obj.V} {y : Y.obj.V}

/-- The vector 1 in the tensor unit is a highest vector of weight zero. -/
theorem unit (D : Datum k ι) : GradedHighest 0 (WeightModule.unit D) (1 : k) := by
  refine ⟨unit_boundedHighest D, one_ne_zero (α := k), ?_⟩
  have e := (WeightModule.unit D).p.proj_basis 0 PUnit.unit
  rw [ite_eq_left (show (WeightModule.unit D).p.degree PUnit.unit = 0 from rfl),
    show (WeightModule.unit D).p.basis PUnit.unit = (1 : k) from
      Basis.singleton_apply PUnit k PUnit.unit] at e
  simp only [Pi.zero_apply, Nat.cast_zero]
  exact e

omit [CharZero k] in
theorem support (h : GradedHighest a X x) (i : X.Index) (hi : X.p.basis.repr x i ≠ 0) :
    X.p.degree i = (fun l => (a l : ℤ)) := by
  have e := X.p.proj_repr (fun l => (a l : ℤ)) x i
  by_contra hn
  rw [h.proj, ite_eq_right hn] at e
  exact hi e

omit [CharZero k] in
theorem map (h : GradedHighest a X x) (f : X ⟶ Y) (hn : f.val.hom.hom x ≠ 0) :
    GradedHighest a Y (f.val.hom.hom x) := by
  refine ⟨h.toBoundedHighest.map D a f.val, hn, ?_⟩
  have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (WeightModule.comm f (fun i => (a i : ℤ)))) x
  exact e.trans (congrArg f.val.hom.hom h.proj)

omit [CharZero k] in
theorem of_injective (f : X ⟶ Y) (hf : Function.Injective f.val.hom.hom)
    (h : GradedHighest a Y (f.val.hom.hom x)) : GradedHighest a X x := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i
    apply hf
    rw [f.val.comm, h.weight i, map_smul]
  · intro i n hn
    apply hf
    rw [f.val.comm, h.killed i n hn, map_zero]
  · intro i n hn
    apply hf
    rw [f.val.comm, h.lower i n hn, map_zero]
  · intro e
    exact h.ne_zero (by rw [e, map_zero])
  · apply hf
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (WeightModule.comm f (fun i => (a i : ℤ)))) x).symm.trans h.proj

omit [CharZero k] in
private theorem coord_exists (p : WeightBasis D X.obj X.Index) (hx : x ≠ 0) :
    ∃ i, p.basis.repr x i ≠ 0 := by
  by_contra! h
  exact hx (p.basis.ext_elem (fun i => by simp [h]))

/-- Tensoring nonzero highest vectors gives a nonzero highest vector of the sum label. -/
theorem tensor (h : GradedHighest a X x) (g : GradedHighest b Y y) :
    GradedHighest (a + b) (WeightModule.tensor X Y) (x ⊗ₜ[k] y) := by
  refine ⟨h.toBoundedHighest.tensor D a g.toBoundedHighest, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := coord_exists (X := X) X.p h.ne_zero
    obtain ⟨j,hj⟩ := coord_exists (X := Y) Y.p g.ne_zero
    intro e
    change x ⊗ₜ[k] y = 0 at e
    have c := congrArg (fun z => (X.p.basis.tensorProduct Y.p.basis).repr z (i,j)) e
    rw [Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at c
    exact mul_ne_zero hj hi c
  · apply (X.p.tensor Y.p).basis.ext_elem
    rintro ⟨i,j⟩
    erw [WeightBasis.proj_repr (X.p.tensor Y.p)]
    split
    · rfl
    · rename_i hn
      symm
      by_contra he
      apply hn
      change (X.p.basis.tensorProduct Y.p.basis).repr (x ⊗ₜ[k] y) (i,j) ≠ 0 at he
      rw [Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at he
      change X.p.degree i + Y.p.degree j = _
      rw [h.support i (right_ne_zero_of_mul he), g.support j (left_ne_zero_of_mul he)]
      ext l
      simp

/-- Some simple factor retains a highest vector of the same integral degree. -/
theorem simple_factor (h : GradedHighest a X x) :
    ∃ Y : WeightModule D, Simple Y ∧ ∃ y : Y.obj.V, GradedHighest a Y y := by
  obtain ⟨s⟩ := LocallyFinite.finite_length k X
  induction s with
  | @zero X hz =>
    have e := congrArg (fun f : X ⟶ X => f.val.hom.hom x) ((Limits.IsZero.iff_id_eq_zero X).mp hz)
    exact (h.ne_zero e).elim
  | snoc S hs hsimple _ ih =>
    by_cases e : S.g.val.hom.hom x = 0
    · let F := WeightModule.forget D ⋙ FiniteModuleRep.forget k (Specialized D)
      have he := hs.map_of_exact F
      have ex : Function.Exact S.f.val.hom.hom S.g.val.hom.hom :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he.exact
      obtain ⟨y,hy⟩ := (ex x).mp e
      rw [← hy] at h
      exact ih (of_injective S.f he.moduleCat_injective_f h)
    · exact ⟨S.X₃, hsimple, _, h.map S.g e⟩

end GradedHighest

/-- The label occurs on a nonzero homogeneous bounded highest vector
in a finite-dimensional graded representation at the chosen parameter. -/
def Realizable (D : Datum k ι) (a : ι → ℕ) : Prop :=
  ∃ X : WeightModule D, ∃ x : X.obj.V, GradedHighest a X x

namespace Realizable

theorem zero (D : Datum k ι) : Realizable D 0 :=
  ⟨_, _, GradedHighest.unit D⟩

theorem add (h : Realizable D a) (g : Realizable D b) : Realizable D (a+b) := by
  obtain ⟨X,x,hx⟩ := h
  obtain ⟨Y,y,hy⟩ := g
  exact ⟨_, _, hx.tensor hy⟩

theorem nsmul (h : Realizable D a) (n : ℕ) : Realizable D (n • a) := by
  induction n with
  | zero => rw [zero_smul]; exact zero D
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem sum {α : Type*} (u : Finset α) (b : α → ι → ℕ) (h : ∀ i ∈ u, Realizable D (b i)) :
    Realizable D (∑ i ∈ u, b i) := by
  induction u using Finset.induction_on with
  | empty => simp [zero]
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem simple (h : Realizable D a) :
    ∃ X : WeightModule D, Simple X ∧ ∃ x : X.obj.V, GradedHighest a X x := by
  obtain ⟨_,_,hx⟩ := h
  exact hx.simple_factor

omit [CharZero k] in
theorem highestVector_ne_zero (h : Realizable D a) : highestVector D a ≠ 0 := by
  obtain ⟨_,_,hx⟩ := h
  exact highestVector_ne_zero_of_target D a hx.toBoundedHighest hx.ne_zero

end Realizable
end CatLib.QuantumGroup.Lusztig
