/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:10:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameNormalization

/-! # Cancellation of the two corrections on each edge -/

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

variable {q : Ordered r 4 →* Ordered r n} {g h : GroupOf r n}
    {B : cocycles₁ (Rep.of ρ)}


theorem Frame.fixed (a : Aligned f δ) (t : Frame σ f q g h) (c : PlaceContinuous κ.toRingHom ρ)
    {w : V}
    (x : ρ (σ (External.Companion.incl _ (q (Four.zero r)))) w = w)
    (y : ρ (σ (External.Companion.incl _ (q (Four.one r)))) w = w) :
    ρ h w = ρ g w := by
  let π : Representation ℂ (GroupOf r n) V := ρ.comp σ.toMonoidHom
  have u : PlaceContinuous κ.toRingHom π := c.comp σ.continuous
  obtain ⟨z,d⟩ := a.surj (loops r f)
  have e : π (extend q z) w = w := by
    obtain ⟨k,rfl⟩ := onto r z
    rw [extend_loops]
    exact sub_eq_zero.mp (profinite_primitive u (B := 0) (.const 0)
      (q := q) rfl rfl (sub_eq_zero.mpr x) (sub_eq_zero.mpr y) k)
  rw [t.rel,← d,← intertwines a q t,map_mul,End.mul_apply]
  exact congrArg (ρ g) e

variable [FiniteDimensional ℂ V]

theorem reverse_ss (s : (along ρ q).IsSemisimpleRepresentation) :
    (along ρ (q.comp (Four.turnPair r))).IsSemisimpleRepresentation := by
  rw [along,extend_rev]
  exact (ss_onto (along ρ q) (onto_extend (Four.turnPair_surjective r))).mpr s

theorem Frame.ss (a : Aligned f δ) (t : Frame σ f q g h) (c : PlaceContinuous κ.toRingHom ρ)
    (s : (along ρ q).IsSemisimpleRepresentation) :
    (along (ρ.comp σ.toMonoidHom) q).IsSemisimpleRepresentation := by
  have d : PlaceContinuous κ.toRingHom (along (ρ.comp σ.toMonoidHom) q) :=
    (c.comp σ.continuous).comp (extend q).continuous
  have j : PlaceContinuous κ.toRingHom (along ρ q) := c.comp (extend q).continuous
  apply (discrete_ss d).mpr
  have y := (discrete_ss j).mp s
  change (discrete (along ρ q)).IsSemisimpleRepresentation at y
  change (discrete (along (ρ.comp σ.toMonoidHom) q)).IsSemisimpleRepresentation
  rw [discrete_along] at y ⊢
  exact (ss_at a q t c).mpr y

/-- Solutions at adjacent vertices differ by the directed readings.
The unprescribed common value is fixed by the two translated generators. -/
theorem Frame.difference (hr : 0 < r) (a : Aligned f δ) (t : Frame σ f q g h)
    (flip : evaluate Growth.second Growth.first f = f⁻¹) (b : Basic κ μ V)
    (c : PlaceContinuous κ.toRingHom ρ)
    (l : PlaceContinuous κ.toRingHom (fun x => (B x : V)))
    (s : (along ρ q).IsSemisimpleRepresentation) {u v : V}
    (x : ρ (σ (External.Companion.incl _ (q (Four.zero r)))) u - u =
      B (σ (External.Companion.incl _ (q (Four.zero r)))))
    (y : ρ (σ (External.Companion.incl _ (q (Four.one r)))) v - v =
      B (σ (External.Companion.incl _ (q (Four.one r)))))
    (gap : u - v = read μ (pulled B σ) q - read μ (pulled B σ) (q.comp (Four.turnPair r))) :
    point B g u - point B h v =
      read (push κ δ μ) B q - read (push κ δ μ) B (q.comp (Four.turnPair r)) := by
  let q' := q.comp (Four.turnPair r)
  let U := read μ (pulled B σ) q
  let W := read μ (pulled B σ) q'
  have m := t.ss a c s
  have d : PlaceContinuous κ.toRingHom (ρ.comp σ.toMonoidHom) := c.comp σ.continuous
  have e : PlaceContinuous κ.toRingHom (fun x => (pulled B σ x : V)) := l.comp σ.continuous
  have fixed := t.fixed a c (w := u - U)
  have common : u - U = v - W := sub_eq_sub_iff_sub_eq_sub.mp gap
  have k : ρ h (u - U) = ρ g (u - U) := by
    apply fixed
    · rw [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp (x.trans (b.starts d e m).symm)
    rw [common,map_sub]
    have k := b.starts d e (reverse_ss m)
    simp only [MonoidHom.comp_apply, (Four.turnPair_endpoints r).1] at k
    exact sub_eq_sub_iff_sub_eq_sub.mp (y.trans k.symm)
  have eq : point B g u - point B h v = point B g U - point B h W := by
    rw [← sub_eq_sub_iff_sub_eq_sub]
    unfold point
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,← map_sub,← map_sub,← common,k]
  obtain ⟨P,o⟩ := projection s
  rw [eq,t.normal a b c l s o,(t.reverse flip).normal a b c l (reverse_ss s) o.back,
    t.same hr l o,sub_sub_sub_cancel_right]

end Move

end Association

end CatLib.Frobenius.Growth
