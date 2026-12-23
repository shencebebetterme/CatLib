/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:01:16 +08:00
-/
module

public import CatLib.HopfAlgebra.TriangularDecomposition

/-! # Coalgebra projections from a balanced triangular decomposition -/

@[expose] public section
noncomputable section
namespace CatLib.TriangularDecomposition
open Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k]

theorem descend {V W U : Type*} [AddCommGroup V] [Module k V] [Coalgebra k V]
    [AddCommGroup W] [Module k W] [Coalgebra k W] [AddCommGroup U] [Module k U] [Coalgebra k U]
    (q : V →ₗc[k] W) (h : Function.Surjective q) (f : V →ₗc[k] U)
    (ker : q.toLinearMap.ker ≤ f.toLinearMap.ker) : ∃ g : W →ₗc[k] U, ∀ v, g (q v) = f v := by
  obtain ⟨s,hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  let g := f.toLinearMap ∘ₗ s
  have e (v : V) : g (q v) = f v := by
    have hz : s (q v) - v ∈ q.toLinearMap.ker := by
      change q (s (q v) - v) = 0
      rw [map_sub,sub_eq_zero]
      exact LinearMap.congr_fun hs (q v)
    have t : f (s (q v) - v) = 0 := ker hz
    rw [map_sub,sub_eq_zero] at t
    exact t
  refine ⟨⟨g,?_,?_⟩,e⟩
  · refine LinearMap.ext fun w => ?_
    obtain ⟨v,rfl⟩ := h w
    rw [LinearMap.comp_apply,e,CoalgHomClass.counit_comp_apply,CoalgHomClass.counit_comp_apply]
  · apply (LinearMap.cancel_right (show Function.Surjective q.toLinearMap from h)).mp
    have eq : g ∘ₗ q.toLinearMap = f.toLinearMap := LinearMap.ext e
    rw [LinearMap.comp_assoc,← q.map_comp_comul,← LinearMap.comp_assoc,← TensorProduct.map_comp,
      eq,LinearMap.comp_assoc,eq,f.map_comp_comul]

variable {T P N H : Type*} [Ring T] [Bialgebra k T] [Ring P] [HopfAlgebra k P]
    [Ring N] [HopfAlgebra k N] [Ring H] [HopfAlgebra k H]

structure SplitTorus (k T P : Type*) [Field k] [Ring T] [Bialgebra k T]
    [Ring P] [HopfAlgebra k P] where
  s : T →ₐc[k] P
  r : P →ₐc[k] T
  retract : ∀ t, r (s t) = t

variable (u : SplitTorus k T P) (v : SplitTorus k T N) (a : P →ₐc[k] H) (b : N →ₐc[k] H)

def relations : Submodule k (P ⊗[k] N) :=
  Submodule.span k {z | ∃ x t y, z = (x * u.s t) ⊗ₜ[k] y - x ⊗ₜ[k] (v.s t * y)}

/-- The underlying multiplication identifies H with the balanced tensor product. -/
structure Balanced : Prop where
  same : ∀ t, a (u.s t) = b (v.s t)
  onto : Function.Surjective (product a.toCoalgHom b.toCoalgHom)
  ker : (product a.toCoalgHom b.toCoalgHom).toLinearMap.ker ≤ relations u v

variable {a b u v} (d : Balanced u v a b)
include d

theorem Balanced.lift {L : Type*} [Ring L] [HopfAlgebra k L] (f : P →ₐc[k] L)
    (g : N →ₐc[k] L) (e : ∀ t, f (u.s t) = g (v.s t)) :
    ∃ p : H →ₗc[k] L, ∀ x y, p (a x * b y) = f x * g y := by
  have ker : relations u v ≤ (product f.toCoalgHom g.toCoalgHom).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,t,y,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,sub_eq_zero]
    change f (x * u.s t) * g y = f x * g (v.s t * y)
    rw [map_mul,map_mul,e,mul_assoc]
  obtain ⟨p,hp⟩ := descend _ d.onto _ (d.ker.trans ker)
  exact ⟨p,fun x y => hp (x ⊗ₜ[k] y)⟩

theorem Balanced.projections :
    ∃ (p : H →ₗc[k] P) (n : H →ₗc[k] N),
      (∀ x y, p (a x * b y) = x * u.s (v.r y)) ∧
      (∀ x y, n (a x * b y) = v.s (u.r x) * y) := by
  obtain ⟨p,hp⟩ := d.lift (BialgHom.id k P) (u.s.comp v.r) (fun t => by simp [v.retract])
  obtain ⟨n,hn⟩ := d.lift (v.s.comp u.r) (BialgHom.id k N) (fun t => by simp [u.retract])
  exact ⟨p,n,hp,hn⟩

end CatLib.TriangularDecomposition
