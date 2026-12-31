/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:52:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralCoordinates

/-! # Prescribing primitives for an arbitrary finite list of spectral tests -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Module Set
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 170000


namespace Coordinates
open Sphere Hodge.Weighted groupCohomology
open Spectrum (circle)
variable {r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {P : Set ℂ}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {α : FreePair → FreePair} {σ : Representation ℂ (Ordered r 4) V}

theorem project {τ : Representation ℂ (Ordered r 4) W}
    {b : cocycles₁ (Rep.of σ)} {c : cocycles₁ (Rep.of τ)} {x : V}
    (h : Core b x) (L : V →ₗ[ℂ] W) (lin : ∀ g v, L (σ g v) = τ g (L v))
    (e : ∀ g, L (b g) = c g) : Core c (L x) := by
  intro y hy
  have t : y ∈ (support b).toSubmodule.map L := (map_support L e).symm ▸ hy
  obtain ⟨v,hv,rfl⟩ := t
  have a (g) : L (shift b v g) = shift c (L v) g := by
    rw [shift_apply,map_sub,map_sub,lin,e,shift_apply]
  exact (show L x - L v ∈ (support (shift c (L v))).toSubmodule from by
    rw [← map_support L a]; exact ⟨_,h v hv,map_sub L x v⟩)

structure Test (r : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  rep : Representation ℂ (Ordered r 4) V
  ss : rep.IsSemisimpleRepresentation
  b : cocycles₁ (Rep.of rep)

namespace Test
variable (κ α) (t : Test r V)

structure Prescribed : Prop where
  level : Level κ α t.rep
  reads : Reads κ α circleᶜ t.b.val
  start : t.b (Four.zero r) = 0

structure Accepts (v : V) : Prop where
  start : diff t.rep v (Four.zero r) = t.b (Four.zero r)
  core : Core t.b v
  extra : t.Prescribed κ α → v = 0

variable [FiniteDimensional ℂ V] {ι : Type} [Fintype ι]

theorem prescribed_bundle (hr : 0 < r) (d : ι → Test r V)
    (q : ∀ i, (d i).Prescribed κ α) :
    let b := together (fun i => (d i).rep) (fun i => (d i).b)
    Core b 0 ∧ diff (bundle (fun i => (d i).rep)) 0 (Four.zero r) = b (Four.zero r) := by
  let τ (i) := (d i).rep
  let c := together τ (fun i => (d i).b)
  have lev : Level κ α (bundle τ) :=
    fun z => Reads.pi (z := fun i => diff (τ i) (z i)) (fun i => (q i).level (z i))
  have m : Reads κ α circleᶜ c.val :=
    Reads.pi (z := fun i => (d i).b.val) (fun i => (q i).reads)
  refine ⟨Coordinates.core hr (bundle_ss (fun i => (d i).ss)) lev m,?_⟩
  rw [diff,map_zero,sub_zero]
  exact funext fun i => (q i).start.symm

theorem finite_list (hr : 0 < r) (d : ι → Test r V) :
    ∃ μ : Weights (Ordered r 4), ∀ i, (d i).Accepts κ α (lift μ (d i).b.val) := by
  let J := {i // (d i).Prescribed κ α}
  let σ (i : ι) := (d i).rep
  let b := together σ (fun i => (d i).b)
  let τ (i : J) := σ i.val
  let c := together τ (fun i => (d i.val).b)
  let L : (ι → V) →ₗ[ℂ] (J → V) := LinearMap.pi fun i => LinearMap.proj i.val
  have ss : (bundle σ).IsSemisimpleRepresentation := bundle_ss (fun i => (d i).ss)
  have lev : Core c 0 ∧ diff (bundle τ) 0 (Four.zero r) = c (Four.zero r) :=
    prescribed_bundle κ α hr (fun i : J => d i.val) (fun i => i.property)
  obtain ⟨z,p⟩ := lev
  obtain ⟨S⟩ := Hodge.fourForms_nonempty hr (ι → V)
  obtain ⟨w,mw⟩ := Hodge.Weighted.select S ss b false
  obtain ⟨v,hv,e,a,u⟩ := Core.correct (b := b) (c := c) hr L (fun _ _ => rfl) (fun _ => rfl) mw.mem mw.start z p
  have cv : Core b v := by simpa using (mw.core hr).add u
  obtain ⟨q,hq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  have eq := (weighted_sum q b.val).trans hq
  refine ⟨weight q,fun i => ?_⟩
  rw [show lift (weight q) (d i).b.val = lift (weight q) b.val i from
    (proj (weight q) b.val i).symm,eq]
  exact ⟨congrFun a i,project (c := (d i).b) cv (LinearMap.proj i) (fun _ _ => rfl) (fun _ => rfl),
    fun o => congrFun e ⟨i,o⟩⟩

end Test

end Coordinates

end CatLib.Frobenius.Growth
