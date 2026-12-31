/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:08:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SubstitutionSections

/-! # Reversal and the invariant part of a coboundary -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge Hodge.Weighted groupCohomology Boundary External
variable {n r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}

namespace Move
variable {π : Representation ℂ (GroupOf r 4) V}
    {μ : Hodge.Weighted.Weights (Ordered r 4)} {P : End ℂ V}


theorem onto_extend {q : Ordered r 4 →* Ordered r n} (s : Surjective q) :
    Surjective (extend q) := by
  intro x
  change x ∈ Set.range (extend q)
  refine (incl_dense _).induction_on x (isCompact_range (extend q).continuous).isClosed ?_
  intro z
  obtain ⟨w,rfl⟩ := s z
  exact ⟨External.Companion.incl _ w, extend_incl q w⟩

theorem Projects.comp (a : Projects π P) {α : GroupOf r 4 →ₜ* GroupOf r 4} (u : Surjective α) :
    Projects (π.comp α.toMonoidHom) P := by
  refine ⟨fun g => a.acts (α g),fun x h => a.fixed x (fun g => ?_)⟩
  obtain ⟨w,rfl⟩ := u g
  exact h w

variable [FiniteDimensional ℂ V]

theorem Basic.value (b : Basic κ μ V) (c : PlaceContinuous κ.toRingHom π)
    (s : π.IsSemisimpleRepresentation) (a : Projects π P) (z : V) :
    lift μ (diff (discrete π) z) = z - P z := by
  let w := lift μ (diff (discrete π) z)
  have h : P (w - z) = w - z := by
    apply a.fixed
    intro g
    have k := congrFun (b.solve π c s z) g
    change π g w - w = π g z - z at k
    rw [map_sub,sub_eq_sub_iff_sub_eq_sub.mp k]
  have i : P w = 0 := by
    rw [show w = _ from rfl, lift_map,show (fun g => P (diff (discrete π) z g)) = 0 from ?_,map_zero]
    funext g
    change P (π _ z - z) = 0
    rw [map_sub,a.acts,sub_self]
  rw [map_sub,i,zero_sub] at h
  exact (sub_eq_iff_eq_add.mp h.symm).trans (by abel)

theorem Basic.normal (b : Basic κ μ V) (c : PlaceContinuous κ.toRingHom π)
    (s : π.IsSemisimpleRepresentation) (z : V) : Normalized μ (discrete π) z := by
  refine ⟨funext fun x => congrFun (b.solve π c s z) (External.Companion.incl _ x),?_⟩
  obtain ⟨P,h⟩ := projection s
  let α := extend (Four.turnPair r)
  have u : Surjective α := onto_extend (Four.turnPair_surjective r)
  rw [b.value c s h]
  refine Eq.trans ?_ (b.value (π := π.comp α.toMonoidHom) (c.comp α.continuous)
    ((ss_onto π u).mpr s) (h.comp u) z)
  apply congrArg (lift μ)
  funext x
  exact congrArg (fun g => π g z - z) (extend_incl (Four.turnPair r) x).symm

end Move

end Association

end CatLib.Frobenius.Growth
