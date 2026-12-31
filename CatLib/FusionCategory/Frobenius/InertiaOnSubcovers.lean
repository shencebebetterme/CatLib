/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:28:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntermediateCovers

/-! # Descent of the inertia test to an intermediate cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

open IsLocalRing

variable {Q : Type} [Group Q] {d : G →* Q}

theorem small_preimage {L : Type} [Field L] (f : L →+* N) (u : L) :
    (W.comap f).valuation u < 1 ↔ W.valuation (f u) < 1 := by
  rw [← not_le,← not_le,← map_one (W.comap f).valuation,← map_one W.valuation,
    ValuationSubring.valuation_le_iff,ValuationSubring.valuation_le_iff]
  apply not_congr
  constructor
  · rintro ⟨a,e⟩
    exact ⟨⟨_,a.2⟩,by change f a.val * f u = 1; rw [← map_mul,e,map_one]⟩
  rintro ⟨a,e⟩
  have h := eq_inv_of_mul_eq_one_left e
  have v : u⁻¹ ∈ W.comap f := by
    change f u⁻¹ ∈ W
    rw [map_inv₀,← h]; exact a.2
  exact ⟨⟨_,v⟩,inv_mul_cancel₀ ((map_ne_zero_iff f f.injective).mp
    (right_ne_zero_of_mul_eq_one e))⟩

namespace Subcover
variable (C : Subcover k ρ d)

variable [Finite G]

theorem trivial (s : Distinct ρ W) (g : G)
    (h : ∀ u ∈ bounded C.τ (W.comap C.i),
      (W.comap C.i).valuation (C.τ (C.π g) u - u) < 1) : d g = 1 := by
  let S := bounded ρ W
  let α := (bounded_stable (ρ := ρ) (W := W)).action
  let f := (residue W).comp (Subring.inclusion (show S ≤ W.toSubring from bounded_le))
  let _ := MulSemiringAction.compHom S (α.comp d.ker.subtype)
  let _ : TopologicalSpace d.ker := ⊥
  have : DiscreteTopology d.ker := ⟨rfl⟩
  have agree (u : S) (a : ∀ h : d.ker, h • u = u) : f (α g u) = f u := by
    have m : u.val ∈ C.L := (C.mem _).mpr (fun j e =>
      congrArg Subtype.val (a ⟨j,e⟩))
    let x : C.L := ⟨_,m⟩
    have w : x ∈ bounded C.τ (W.comap C.i) := by
      apply bounded_iff.mpr
      intro y
      obtain ⟨y,rfl⟩ := C.act.rangeRestrict_surjective y
      change C.i (C.τ (C.π y) x) ∈ W
      rw [C.action]
      exact bounded_iff.mp u.2 y
    have r := (small_preimage _ _).mp (h _ w)
    rw [map_sub,C.action] at r
    rw [RingHom.comp_apply,RingHom.comp_apply,← sub_eq_zero,← map_sub,
      residue_eq_zero_iff,W.valuation_lt_one_iff]
    exact r
  obtain ⟨a,e⟩ := Affine.conjugate_lifts (G := d.ker) (fun _ => IsLocallyConstant.of_discrete _)
    (f.comp (α g).toRingHom) f agree
  have one : g*a.val⁻¹ = 1 := by
    apply s
    intro x hx
    let u : S := ⟨x,hx⟩
    have v := e (α a.val⁻¹ u)
    change f (α a.val (α a.val⁻¹ u)) = f (α g (α a.val⁻¹ u)) at v
    rw [← RingAut.mul_apply,← map_mul,mul_inv_cancel,map_one,RingAut.one_apply,
      ← RingAut.mul_apply,← map_mul] at v
    rw [RingHom.comp_apply,RingHom.comp_apply,← sub_eq_zero,← map_sub,
      residue_eq_zero_iff,W.valuation_lt_one_iff] at v
    rw [Valuation.map_sub_swap]
    exact v
  exact (mul_inv_eq_one.mp one) ▸ (show d a.val = 1 from a.2)

theorem ker (s : Distinct ρ W) (g : G) : C.π g = 1 ↔ d g = 1 := by
  constructor
  · intro e
    apply C.trivial s g
    intro u _
    rw [e,map_one,RingAut.one_apply,sub_self,map_zero]
    exact zero_lt_one
  intro e
  apply Subtype.ext
  apply RingEquiv.ext
  intro x
  apply C.i.injective
  exact (C.move g x).trans (((C.mem _).mp x.2) _ e)

theorem distinct (s : Distinct ρ W) : Distinct C.τ (W.comap C.i) := by
  intro g h
  obtain ⟨a,rfl⟩ := C.act.rangeRestrict_surjective g
  exact (C.ker s a).mpr (C.trivial s a h)

end Subcover

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
