/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:20:36 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MatrixDescent.Finite

/-! # Adjoining a basis to a consistent diagram

Adding the columns of a basis as maps from the unit specifies a unique
comparison matrix at that object. The stabilization lemma permits us
to choose this basis while preserving finite satisfiability for all
other objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixDescent

open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {d : ι → ℕ} {K L : Type*} [Field K] [Field L]

/-- An arrow from the ground field picking out a column of the
inverse change-of-basis matrix. -/
def column (x : ι) (m : GL (Fin (d x)) K) (j : Fin (d x)) : Arrow d K :=
  ⟨.unit,.single x,Matrix.of fun i _ => m⁻¹ i j⟩

variable (σ τ : K →+* L)

theorem column_iff (x : ι) (m : GL (Fin (d x)) K) (g : Frames d L) :
    (∀ j, (column x m j).Intertwines σ τ g) ↔
      g x = (GeneralLinearGroup.map τ m)⁻¹ * GeneralLinearGroup.map σ m := by
  have e (j : Fin (d x)) : (column x m j).Intertwines σ τ g ↔
      ∀ i, (g x * (GeneralLinearGroup.map σ m)⁻¹) i j =
        (GeneralLinearGroup.map τ m)⁻¹ i j := by
    rw [Arrow.Intertwines]
    have e : (column x m j).dom.matrix g = 1 := rfl
    rw [e, Matrix.mul_one]
    exact ⟨fun h i => congrArg (fun A => A i ()) h,fun h => Matrix.ext fun i _ => h i⟩
  simp_rw [e]
  rw [← mul_inv_eq_iff_eq_mul]
  exact ⟨fun h => Units.ext (Matrix.ext fun i j => h j i),fun h _ _ => by rw [h]⟩

/-- Any consistent diagram is contained in a maximal one. Chain unions
work because every constraint is tested on a finite collection. -/
theorem maximal_diagram (S : Set (Arrow d K)) (h : Consistent σ τ S) :
    ∃ T, S ⊆ T ∧ Maximal (Consistent σ τ) T := by
  refine zorn_subset_nonempty {T | Consistent σ τ T} ?_ S h
  intro c hc chain ne
  refine ⟨⋃₀ c,?_,fun _ ht => Set.subset_sUnion_of_mem ht⟩
  intro D hD
  obtain ⟨U,hU,sub⟩ :=
    chain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion ne D.finite_toSet hD
  exact hc hU D sub

section

variable {k : Type*} [Field k] [Algebra k K] [Algebra k L] [IsAlgClosed k] [IsAlgClosed K]
    [IsAlgClosed L] (s t : K →ₐ[k] L)
    (inj : Function.Injective (Algebra.TensorProduct.lift s t (fun _ _ => Commute.all _ _)))

include inj

/-- One may prescribe a suitable basis at any given object. -/
theorem adjoin_columns (S : Set (Arrow d K)) (h : Consistent s.toRingHom t.toRingHom S)
    (x : ι) :
    ∃ m : GL (Fin (d x)) K, Consistent s.toRingHom t.toRingHom (S ∪ Set.range (column x m)) := by
  classical
  obtain ⟨D,hD,stable⟩ := stable_projection s.toRingHom t.toRingHom x S h
  obtain ⟨f,hf⟩ := finite_transition s t inj x D (h D hD)
  refine ⟨f x,fun E hE => ?_⟩
  let T := E.filter (· ∈ S)
  have sub : (↑(D ∪ T) : Set (Arrow d K)) ⊆ S := by
    intro a ha
    exact (Finset.mem_union.mp ha).elim (fun e => hD e) (fun e => (Finset.mem_filter.mp e).2)
  have mem : transition s.toRingHom t.toRingHom f x ∈
      projection s.toRingHom t.toRingHom x (D ∪ T) := by
    rw [stable _ sub Finset.subset_union_left]
    exact ⟨_,hf,rfl⟩
  obtain ⟨g,hg,e⟩ := mem
  refine ⟨g,fun a ha => ?_⟩
  rcases hE ha with hs | ⟨j,rfl⟩
  · exact hg _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hs⟩))
  · exact (column_iff s.toRingHom t.toRingHom x (f x) g).mpr e j

/-- Every maximal consistent diagram already contains full frames. -/
theorem maximal_frames (S : Set (Arrow d K))
    (h : Maximal (Consistent s.toRingHom t.toRingHom) S) :
    ∃ f : Frames d K, ∀ x j, column x (f x) j ∈ S := by
  choose m hm using adjoin_columns s t inj S h.1
  exact ⟨m,fun x j => h.2 (hm x) Set.subset_union_left (Or.inr ⟨j,rfl⟩)⟩

end

end CatLib.Affine.MatrixDescent
