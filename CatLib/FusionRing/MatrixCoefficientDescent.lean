/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:27:00 +08:00
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Descent from one nonzero matrix coefficient

Let a ring act irreducibly on a vector space over L. A cyclic vector
and a nonzero functional give a scalar function on the ring. If its
values are in a subfield K, an orbit basis realizes the representation
over K. Traces give such a function whenever the K-span of the action
contains a rank-one operator.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Ring A] {L : Type*} [Field L]
    {V : Type*} [AddCommGroup V] [Module L V]
    (ρ : A →+* Module.End L V)
    (irr : ∀ W : Submodule L V, (∀ a : A, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)

include irr in
private theorem orbit_span {v : V} (hv : v ≠ 0) :
    ⊤ ≤ Submodule.span L (Set.range fun a => ρ a v) := by
  let W := Submodule.span L (Set.range fun a => ρ a v)
  have stable (a : A) : W ≤ W.comap (ρ a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    exact Submodule.subset_span (s := Set.range fun c => ρ c v)
      ⟨a * b, by simp⟩
  rcases irr W (fun a _ h => stable a h) with e | e
  · have h : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
    exact (hv (by simpa [e] using h)).elim
  · exact e.ge

include irr in
private theorem separate_orbit {f : V →ₗ[L] L} (hf : f ≠ 0) {v w : V}
    (h : ∀ a, f (ρ a v) = f (ρ a w)) : v = w := by
  by_contra ne
  have ker : ⊤ ≤ LinearMap.ker f := by
    refine (orbit_span ρ irr (sub_ne_zero.mpr ne)).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨a,rfl⟩
    change f (ρ a (v - w)) = 0
    rw [map_sub, map_sub, h, sub_self]
  exact hf (LinearMap.ker_eq_top.mp (top_unique ker))

variable [FiniteDimensional L V] [CharZero L] (K : IntermediateField ℚ L)

include irr in
/-- An orbit basis whose action matrices have every entry in K. -/
theorem exists_basis_of_matrix_coefficient {v : V} {f : V →ₗ[L] L} (hv : v ≠ 0) (hf : f ≠ 0)
    (h : ∀ a, f (ρ a v) ∈ K) :
    ∃ b : Basis (Fin (finrank L V)) L V, ∀ a i j, LinearMap.toMatrix b b (ρ a) i j ∈ K := by
  let s := orbit_span ρ irr hv
  let c := Basis.ofSpan s
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis c).symm
  let b := c.reindex e
  have orb (i) : ∃ a, ρ a v = b i :=
    Basis.ofSpan_subset s ⟨e.symm i, (c.reindex_apply e i).symm⟩
  let u := Algebra.linearMap K L
  obtain ⟨p,hp⟩ := u.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have fixed (x : K) : p (x : L) = x := LinearMap.congr_fun hp x
  let q := u.comp p
  have fix {x : L} (hx : x ∈ K) : q x = x :=
    congrArg u (fixed ⟨x,hx⟩)
  have scale {x : L} (hx : x ∈ K) (z : L) : q (z * x) = q z * x := by
    rw [mul_comm, mul_comm (q z)]
    exact q.map_smul (⟨x,hx⟩ : K) z
  have rational (a : A) (i) : f (ρ a (b i)) ∈ K := by
    obtain ⟨t,ht⟩ := orb i
    rw [← ht, ← Module.End.mul_apply, ← map_mul]
    exact h _
  refine ⟨b,fun a i j => ?_⟩
  let x := ρ a (b j)
  have value (t : A) : f (ρ t x) ∈ K := by
    rw [show x = _ from rfl, ← Module.End.mul_apply, ← map_mul]
    exact rational _ _
  have eq : (∑ i, q (b.repr x i) • b i) = x := by
    apply separate_orbit ρ irr hf
    intro t
    have aeq := congrArg (fun y => f (ρ t y)) (b.sum_repr x)
    simp only [map_sum, map_smul, smul_eq_mul] at aeq ⊢
    rw [← fix (value t), ← aeq, map_sum]
    exact Finset.sum_congr rfl fun i _ => (scale (rational t i) _).symm
  have entry := congrArg (b.coord i) eq
  simp only [map_sum, map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at entry
  rw [LinearMap.toMatrix_apply]
  change b.repr x i ∈ K
  rw [← entry]
  exact (p (b.repr x i)).property

/-- A rank-one linear combination of action matrices turns a trace into
a single matrix coefficient. -/
theorem matrix_coefficient_mem_of_rank_one {v : V} {f : V →ₗ[L] L}
    (ht : ∀ a, LinearMap.trace L V (ρ a) ∈ K)
    {R : IntermediateField ℚ L} (le : R ≤ K)
    (hr : f.smulRight v ∈ Submodule.span R (Set.range ρ)) (a : A) :
    f (ρ a v) ∈ K := by
  have h (B : Module.End L V) (hb : B ∈ Submodule.span R (Set.range ρ)) :
      LinearMap.trace L V (ρ a * B) ∈ K := by
    induction hb using Submodule.span_induction with
    | mem B h =>
      obtain ⟨b,rfl⟩ := h
      rw [← map_mul]
      exact ht _
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add]; exact K.add_mem hx hy
    | smul c x _ hx =>
      change LinearMap.trace L V (ρ a * ((c : L) • x)) ∈ K
      rw [mul_smul_comm, map_smul, smul_eq_mul]
      exact K.mul_mem (le c.property) hx
  have eq : ρ a * f.smulRight v = f.smulRight (ρ a v) := by
    ext x
    simp
  simpa only [eq, LinearMap.trace_smulRight] using h _ hr

end CatLib
