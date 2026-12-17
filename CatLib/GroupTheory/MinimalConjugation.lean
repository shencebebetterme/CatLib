/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:56:25 +08:00
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Conjugation on a minimal normal p-subgroup

The conjugation action factors through the quotient by the centralizer.
If the normal p-subgroup is minimal, this quotient has no nontrivial
normal p-subgroup. Indeed such a subgroup must have a second fixed point
besides the identity, so its fixed subgroup is the entire minimal group.
-/

@[expose] public section
namespace CatLib

open Subgroup

variable {G : Type*} [Group G] (A : Subgroup G) [A.Normal]

/-- Conjugation on the subgroup, factored through the centralizer quotient. -/
def centralizerAction : G ⧸ centralizer (A : Set G) →* MulAut A :=
  QuotientGroup.lift _ MulAut.conjNormal (by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    ext a
    change x * (a : G) * x⁻¹ = a
    rw [← mem_centralizer_iff.mp hx _ a.property, mul_inv_cancel_right])

@[simp]
theorem centralizerAction_mk (x : G) :
    centralizerAction A (QuotientGroup.mk' (centralizer (A : Set G)) x) = MulAut.conjNormal x :=
  rfl

/-- Minimality kills every normal p-subgroup of the faithful action. -/
theorem eq_bot_normal_pgroup_centralizer_quotient [Finite G] {p : ℕ} [Fact p.Prime]
    (ne : A ≠ ⊥) (minimal : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → K ≤ A → A ≤ K)
    (pa : IsPGroup p A) (T : Subgroup (G ⧸ centralizer (A : Set G))) [T.Normal]
    (pt : IsPGroup p T) : T = ⊥ := by
  let C := centralizer (A : Set G)
  let π := QuotientGroup.mk' C
  let H := T.comap π
  let := MulAction.compHom A ((centralizerAction A).comp T.subtype)
  obtain ⟨n, pos, size⟩ := pa.nontrivial_iff_card.mp (A.nontrivial_iff_ne_bot.mpr ne)
  have d : p ∣ Nat.card A := size.symm ▸ dvd_pow_self _ pos.ne'
  have one : (1 : A) ∈ MulAction.fixedPoints T A := by
    intro y
    exact map_one (centralizerAction A y.val)
  obtain ⟨x, fix, nx⟩ := pt.exists_fixed_point_of_prime_dvd_card_of_fixed_point A d one
  have xc : x.val ∈ centralizer (H : Set G) := by
    apply mem_centralizer_iff.mpr
    intro y hy
    have eq : y * (x : G) * y⁻¹ = x := congrArg A.subtype (fix (⟨π y, hy⟩ : T))
    exact mul_inv_eq_iff_eq_mul.mp eq
  have non : A ⊓ centralizer (H : Set G) ≠ ⊥ := by
    intro eq
    have mem : x.val ∈ A ⊓ centralizer (H : Set G) := ⟨x.property, xc⟩
    rw [eq, mem_bot] at mem
    exact nx (Subtype.ext mem.symm)
  have le : H ≤ C :=
    le_centralizer_iff.mpr ((minimal _ inferInstance non inf_le_left).trans inf_le_right)
  apply bot_unique
  intro t ht
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective C t
  exact (QuotientGroup.eq_one_iff _).mpr (le (show y ∈ H from ht))

end CatLib
