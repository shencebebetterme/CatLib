/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:43:32 +08:00
-/
module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Field.Basic

/-! # Linear projective right actions with a prescribed multiplier

We retain the linear lifts r_x. Their scalar factors matter for the
restriction of a twisted groupoid representation to an isotropy group.
-/

@[expose] public section
namespace CatLib
variable {k H : Type*} [Field k] [Monoid H] {α : H → H → kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A projective right action with fixed multiplier α, in the order
r_y(r_x v) = α(x,y) r_{xy} v. -/
structure ProjectiveRightAction (α : H → H → kˣ) (V : Type*) [AddCommGroup V] [Module k V] where
  /-- The invertible linear lift r_x of each projective operator. -/
  act : H → V ≃ₗ[k] V
  /-- The identity acts as the identity linear transformation. -/
  one : ∀ v, act 1 v = v
  /-- The factor set α records the discrepancy in the multiplication law. -/
  comp : ∀ x y v, act y (act x v) = (α x y : k) • act (x*y) v

namespace ProjectiveRightAction
variable (r : ProjectiveRightAction α V) (s : ProjectiveRightAction α W)

/-- Irreducibility means V ≠ 0 and the only invariant subspaces are 0 and V. -/
def Irreducible : Prop := Nontrivial V ∧ ∀ U : Submodule k V,
  (∀ x v, v ∈ U → r.act x v ∈ U) → U = ⊥ ∨ U = ⊤

/-- An isomorphism of projective representations with fixed multiplier is
a linear isomorphism f satisfying f r_x = s_x f for all x. -/
structure IntertwiningEquiv where
  /-- The change of vector space f : V ≃ W. -/
  equiv : V ≃ₗ[k] W
  /-- The diagram of the two projective actions commutes on each vector. -/
  comm : ∀ x v, equiv (r.act x v) = s.act x (equiv v)

namespace IntertwiningEquiv
variable {r s} {U : Type*} [AddCommGroup U] [Module k U] {t : ProjectiveRightAction α U}

/-- Invert a change of projective coordinates V ≃ W. -/
def symm (f : IntertwiningEquiv r s) : IntertwiningEquiv s r where
  equiv := f.equiv.symm
  comm x w := by
    apply f.equiv.injective
    rw [LinearEquiv.apply_symm_apply, f.comm, LinearEquiv.apply_symm_apply]

/-- Compose two isomorphisms V ≃ W ≃ U of projective representations. -/
def trans (f : IntertwiningEquiv r s) (g : IntertwiningEquiv s t) : IntertwiningEquiv r t where
  equiv := f.equiv.trans g.equiv
  comm x v := by simp only [LinearEquiv.trans_apply, f.comm, g.comm]

/-- Pull irreducibility back along a projective intertwiner V ≃ W. -/
theorem irreducible (f : IntertwiningEquiv r s) (irr : s.Irreducible) : r.Irreducible := by
  have := irr.1
  refine ⟨f.equiv.symm.injective.nontrivial, fun P stable => ?_⟩
  have h := irr.2 (P.map f.equiv.toLinearMap) (by
    rintro x _ ⟨v,hv,rfl⟩
    exact ⟨r.act x v,stable x v hv,f.comm x v⟩)
  rcases h with h | h
  · left
    apply bot_unique
    intro v hv
    have mem : f.equiv v ∈ P.map f.equiv.toLinearMap := ⟨v,hv,rfl⟩
    rw [h,Submodule.mem_bot] at mem
    exact (Submodule.mem_bot k).mpr (f.equiv.injective (mem.trans (map_zero _).symm))
  · right
    apply top_unique
    intro v _
    have hv : f.equiv v ∈ P.map f.equiv.toLinearMap := by rw [h]; trivial
    obtain ⟨w,hw,eq⟩ := hv
    exact f.equiv.injective eq ▸ hw

end IntertwiningEquiv

/-- A projective representation is irreducible iff every nonzero orbit spans V. -/
theorem irreducible_iff_span : r.Irreducible ↔ Nontrivial V ∧ ∀ v : V, v ≠ 0 →
    Submodule.span k (Set.range fun x => r.act x v) = ⊤ := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro irr v hv
    let U := Submodule.span k (Set.range fun x => r.act x v)
    have stable (x : H) (w : V) (hw : w ∈ U) : r.act x w ∈ U := by
      induction hw using Submodule.span_induction with
      | mem w h =>
        obtain ⟨y,rfl⟩ := h
        rw [r.comp]
        exact U.smul_mem _ (Submodule.subset_span ⟨y*x,rfl⟩)
      | zero => simp
      | add v w _ _ i j => rw [map_add]; exact U.add_mem i j
      | smul a v _ i => rw [map_smul]; exact U.smul_mem _ i
    have mem : v ∈ U := Submodule.subset_span ⟨1,r.one v⟩
    exact (irr U stable).resolve_left (fun e => hv ((Submodule.mem_bot k).mp (e ▸ mem)))
  · intro cyclic U stable
    refine or_iff_not_imp_left.mpr fun ne => ?_
    obtain ⟨v,hv,h⟩ := U.ne_bot_iff.mp ne
    apply top_unique
    rw [← cyclic v h]
    exact Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact stable x v hv)

end ProjectiveRightAction
end CatLib
