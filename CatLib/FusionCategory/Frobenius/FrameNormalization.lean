/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:09:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineFrames

/-! # The affine correction at a directed side -/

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


abbrev read (μ : Hodge.Weighted.Weights (Ordered r 4)) (B : cocycles₁ (Rep.of ρ))
    (q : Ordered r 4 →* Ordered r n) [FiniteDimensional ℂ V] :=
  lift μ (fun z => B (External.Companion.incl _ (q z)))

abbrev pulled (B : cocycles₁ (Rep.of ρ)) (σ : GroupOf r n →ₜ* GroupOf r n) :=
  restrict B σ.toMonoidHom

variable [FiniteDimensional ℂ V]

theorem Basic.starts (b : Basic κ μ V) (c : PlaceContinuous κ.toRingHom ρ)
    (l : PlaceContinuous κ.toRingHom (fun x => (B x : V)))
    (s : (along ρ q).IsSemisimpleRepresentation) :
    let x := External.Companion.incl _ (q (Four.zero r))
    ρ x (read μ B q) - read μ B q = B x := by
  have j := b.start (along ρ q) (c.comp (extend q).continuous) s
    (restrict B (extend q).toMonoidHom) (l.comp (extend q).continuous)
  change ρ (extend q (External.Companion.incl _ (Four.zero r)))
      (lift μ (fun z => B (extend q (External.Companion.incl _ z)))) -
    lift μ (fun z => B (extend q (External.Companion.incl _ z))) =
      B (extend q (External.Companion.incl _ (Four.zero r))) at j
  simp only [extend_incl] at j
  exact j

theorem Frame.normal (a : Aligned f δ) (t : Frame σ f q g h) (b : Basic κ μ V)
    (c : PlaceContinuous κ.toRingHom ρ)
    (l : PlaceContinuous κ.toRingHom (fun x => (B x : V)))
    (s : (along ρ q).IsSemisimpleRepresentation) (u : Projects (along ρ q) P) :
    point B g (read μ (pulled B σ) q) = read (push κ δ μ) B q - P (B g) := by
  have j (z : GroupOf r 4) :
      ρ g (B (σ (extend q z))) =
        B (extend q (δ z)) + diff (along ρ q) (B g) (δ z) := by
    have d := (action B g (σ (extend q z))).symm.trans
      ((congrArg B.val (intertwines a q t z)).trans (action B (extend q (δ z)) g))
    change _ = _ + (ρ (extend q (δ z)) (B g) - B g)
    rw [eq_sub_of_add_eq d]; abel
  let π := along ρ q
  have w : PlaceContinuous κ.toRingHom π := c.comp (extend q).continuous
  have y : PlaceContinuous κ.toRingHom (diff π (B g)) :=
    (w.map (LinearMap.applyₗ (B g))).sub (.const _)
  have eq : ρ g (read μ (pulled B σ) q) =
      read (push κ δ μ) B q + lift (push κ δ μ) (diff (discrete π) (B g)) := by
    have e := push_lift κ δ μ (b := fun z => (B (extend q z) : V)) (l.comp (extend q).continuous)
    simp only [extend_incl] at e
    rw [show read (push κ δ μ) B q = _ from e]
    change ρ g (lift μ (fun z => B (σ (External.Companion.incl _ (q z))))) =
      _ + lift _ (fun z => diff π (B g) (External.Companion.incl _ z))
    rw [push_lift κ δ μ y,lift_map,← map_add]
    apply congrArg (lift μ)
    funext z
    simpa only [extend_incl,Pi.add_apply,π] using! j (External.Companion.incl _ z)
  rw [point,eq,(b.push a).value w s u]
  abel

end Move

end Association

end CatLib.Frobenius.Growth
