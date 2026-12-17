/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:10:04 +08:00
-/
module

public import CatLib.FusionRing.ProjectiveCocycle
public import Mathlib.RepresentationTheory.Basic

/-! # From a split projective action to an ordinary semilinear action

If the scalar discrepancy is a coboundary, division of the lifts
by a trivializing cochain restores the group law. The corrected
action is a representation of the group on the additive module.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A : Type*} [Ring A] {L : Type*} [Field L]
    {V : Type*} [AddCommGroup V] [Module L V] (ρ : A →+* End L V)
    {G : Type*} [Group G] [TopologicalSpace G] [MulSemiringAction G L]
    (T : G → (V ≃+ V)) (semilin : ∀ g (c : L) v, T g (c • v) = (g • c) • T g v)
    (inter : ∀ g a v, T g (ρ a v) = ρ a (T g v))
    (lc : ∀ v, IsLocallyConstant (fun g => T g v))

include semilin inter lc in
theorem linearize_lifts (b : G → Lˣ) (hb : IsLocallyConstant b)
    (eq : ∀ g h v, T g (T h v) =
      ((g • (b h : L)) / (b (g*h) : L) * (b g : L)) • T (g*h) v) :
    ∃ τ : Representation ℤ G V,
      (∀ g (c : L) v, τ g (c • v) = (g • c) • τ g v) ∧
      (∀ g a v, τ g (ρ a v) = ρ a (τ g v)) ∧
      (∀ v, IsLocallyConstant (fun g => τ g v)) := by
  let f (g : G) : End ℤ V :=
    AddMonoidHom.toIntLinearMap
      (⟨⟨fun v => (b g : L)⁻¹ • T g v, by simp⟩, by intros; simp [smul_add]⟩ : V →+ V)
  have apply (g : G) (v : V) : f g v = (b g : L)⁻¹ • T g v := rfl
  have mul (g h : G) : f (g*h) = f g * f h := by
    ext v
    rw [Module.End.mul_apply,apply,apply,apply,semilin,eq,smul_smul,smul_smul]
    have ne : g • (b h : L) ≠ 0 := by
      exact fun z => (b h).ne_zero ((MulSemiringAction.toRingEquiv G L g).injective
        (z.trans (map_zero _).symm))
    have inv : g • (b h : L)⁻¹ = (g • (b h : L))⁻¹ :=
      map_inv₀ (MulSemiringAction.toRingHom G L g) (b h : L)
    rw [inv]
    congr 1
    field_simp
  have one : f 1 = 1 := by
    have inj : Function.Injective (f 1) :=
      (smul_right_injective V (inv_ne_zero (b 1).ne_zero)).comp (T 1).injective
    ext v
    apply inj
    rw [Module.End.one_apply,← Module.End.mul_apply, ← mul, one_mul]
  let τ : Representation ℤ G V := ⟨⟨f,one⟩,mul⟩
  refine ⟨τ,?_,?_,?_⟩
  · intro g c v
    change f g _ = _ • f g _
    rw [apply,apply,semilin,smul_comm]
  · intro g a v
    change f g (ρ a v) = ρ a (f g v)
    rw [apply,apply,inter,map_smul]
  · intro v
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [hb.eventually_eq g,(lc v).eventually_eq g] with h e d
    change f h v = f g v
    rw [apply,apply,e,show T h v = T g v from d]

end CatLib.ActionSpan
