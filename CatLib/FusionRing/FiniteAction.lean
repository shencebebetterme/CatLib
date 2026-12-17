/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:21:32 +08:00
-/
module

public import CatLib.FusionRing.ActionSpan

/-! # Finite dimension from irreducibility

An irreducible representation of a ring with a finite integral basis
is spanned by the images of a single vector under the basis elements.
-/

@[expose] public section
namespace CatLib.ActionSpan
open Module
set_option backward.isDefEq.respectTransparency false

theorem finite_of_integral_basis {A : Type*} [Ring A] {I : Type*} [Fintype I]
    (b : Basis I ℤ A) {L : Type*} [Field L] {V : Type*} [AddCommGroup V] [Module L V]
    [Nontrivial V] (ρ : A →+* End L V)
    (irr : ∀ U : Submodule L V, (∀ a : A, ∀ v ∈ U, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤) :
    FiniteDimensional L V := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let W := Submodule.span L (Set.range fun i => ρ (b i) v)
  have mem (a : A) : ρ a v ∈ W := by
    rw [← b.sum_repr a,map_sum,LinearMap.sum_apply]
    refine W.sum_mem fun i _ => ?_
    rw [map_zsmul,LinearMap.smul_apply]
    exact W.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨i,rfl⟩) _
  have stable (a : A) : W ≤ W.comap (ρ a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact show ρ a (ρ (b i) v) ∈ W from by
      simpa only [map_mul,Module.End.mul_apply] using mem (a * b i)
  have ne : W ≠ ⊥ := by
    intro e
    have h := mem 1
    rw [e,map_one,Module.End.one_apply] at h
    exact hv h
  have top := (irr W fun a _ h => stable a h).resolve_left ne
  rw [FiniteDimensional,Module.finite_def,← top]
  exact Submodule.fg_span (Set.finite_range _)

end CatLib.ActionSpan
