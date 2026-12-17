/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra

/-! # Grouplike elements and one-dimensional subcoalgebras (§1.9.8) -/

@[expose] public section
noncomputable section

namespace CatLib

open Coalgebra TensorProduct Module Submodule
open scoped TensorProduct Classical

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- A vector subspace is a subcoalgebra if its coproduct lands in its tensor square.
Over a field the tensor of the inclusions is injective. -/
def IsSubcoalgebra (U : Submodule k C) : Prop :=
  ∀ x ∈ U, comul x ∈ LinearMap.range (TensorProduct.map U.subtype U.subtype)

/-- The line through a grouplike is a one-dimensional subcoalgebra. -/
def groupLikeLine (g : GroupLike k C) :
    {U : Submodule k C // Module.finrank k U = 1 ∧ IsSubcoalgebra U} := by
  let U := k ∙ g.val
  refine ⟨U, finrank_span_singleton g.isGroupLikeElem_val.ne_zero, ?_⟩
  intro x hx
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
  let v : U := ⟨g.val, mem_span_singleton_self _⟩
  exact ⟨c • (v ⊗ₜ[k] v), by simp [v, g.isGroupLikeElem_val.comul_eq_tmul_self]⟩

theorem groupLikeLine_injective : Function.Injective (groupLikeLine (k := k) (C := C)) := by
  intro g h eq
  have lines := congrArg Subtype.val eq
  change k ∙ g.val = k ∙ h.val at lines
  have mem : g.val ∈ k ∙ h.val := lines ▸ mem_span_singleton_self _
  obtain ⟨c, hc⟩ := mem_span_singleton.mp mem
  have e := congrArg (counit (R := k)) hc
  simp [h.isGroupLikeElem_val.counit_eq_one, g.isGroupLikeElem_val.counit_eq_one] at e
  exact GroupLike.val_injective (by simpa [e] using hc.symm)

theorem groupLikeLine_surjective : Function.Surjective (groupLikeLine (k := k) (C := C)) := by
  rintro ⟨U, dim, stable⟩
  obtain ⟨v, hv, nz⟩ := U.ne_bot_iff.mp (U.isAtom_iff_finrank_eq_one.mpr dim).ne_bot
  let u : U := ⟨v, hv⟩
  have un : u ≠ 0 := fun h => nz (congrArg Subtype.val h)
  have expand (z : U ⊗[k] U) :
      ∃ c : k, TensorProduct.map U.subtype U.subtype z = c • (v ⊗ₜ[k] v) := by
    induction z with
    | tmul a b =>
      obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one dim un a
      obtain ⟨s, rfl⟩ := exists_smul_eq_of_finrank_eq_one dim un b
      exact ⟨r*s, by simp [u, smul_tmul', tmul_smul, mul_smul, smul_comm r s]⟩
    | add a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r+s, by simp [hr, hs, add_smul]⟩
  obtain ⟨z, hz⟩ := stable v hv
  obtain ⟨c, hc⟩ := expand z
  have delta := hz.symm.trans hc
  have eps : c * counit (R := k) v = 1 := by
    apply (smul_left_injective k nz)
    have e := congrArg (fun t => TensorProduct.lid k C ((counit (R := k)).rTensor C t)) delta
    simpa [mul_smul] using e.symm
  have g : IsGroupLikeElem k (c • v) := {
    counit_eq_one := by simpa using eps
    comul_eq_tmul_self := by rw [map_smul, delta, smul_tmul', tmul_smul] }
  refine ⟨⟨_, g⟩, Subtype.ext ?_⟩
  exact (eq_span_singleton_of_mem_of_finrank_eq_one dim (U.smul_mem c hv) g.ne_zero).symm

/-- EGNO 1.9.8. The bijection sends each grouplike to its span. -/
def groupLikeEquivSubcoalgebraLine :
    GroupLike k C ≃ {U : Submodule k C // Module.finrank k U = 1 ∧ IsSubcoalgebra U} :=
  Equiv.ofBijective groupLikeLine ⟨groupLikeLine_injective, groupLikeLine_surjective⟩

end CatLib
