/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:07:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SubstitutedWeights

/-! # Four-point normalization at one coefficient place -/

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


/-- The projection onto invariants is characterized by equivariance and
its effect on invariant vectors. -/
structure Projects (π : Representation ℂ (GroupOf r 4) V) (P : End ℂ V) : Prop where
  acts : ∀ g x, P (π g x) = P x
  fixed : ∀ x, (∀ g, π g x = x) → P x = x

theorem projection (s : π.IsSemisimpleRepresentation) : ∃ P, Projects π P := by
  let U : Subrepresentation π :=
    { toSubmodule := π.invariants
      apply_mem_toSubmodule := fun g {x} h => by rw [h g]; exact h }
  obtain ⟨q,i,e⟩ := Constituent.split s U
  let P := U.toSubmodule.subtype.comp q
  refine ⟨P,fun g x => ?_,fun x h => congrArg Subtype.val (i ⟨x,h⟩)⟩
  change (q _).val = _
  rw [e]
  exact (show ∀ a, π a (q x) = (q x : V) from (q x).property) g

theorem Projects.kills (hr : 0 < r) (a : Projects π P)
    {b : cocycles₁ (Rep.of π)} (c : PlaceContinuous κ.toRingHom (fun x => (b x : V)))
    (g : GroupOf r 4) : P (b g) = 0 :=
  (c.map P).dense_ext (.const 0) (incl_dense _) (torsion_kills hr
    (restrict b (External.Companion.incl _)) P (fun _ => a.acts _)) g

variable [FiniteDimensional ℂ V]

/-- Only cocycles continuous at this place enter a single translation.
The normalization is imposed on the entire completed group. -/
structure Basic (κ : ℂ ≃+* PadicAlgCl ℓ) (μ : Hodge.Weighted.Weights (Ordered r 4))
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] : Prop where
  start : ∀ π : Representation ℂ (GroupOf r 4) V, PlaceContinuous κ.toRingHom π →
    π.IsSemisimpleRepresentation → ∀ b : cocycles₁ (Rep.of π),
    PlaceContinuous κ.toRingHom (fun x => (b x : V)) →
    let x := External.Companion.incl _ (Four.zero r)
    diff π (lift μ (fun z => b (External.Companion.incl _ z))) x = b x
  solve : ∀ π : Representation ℂ (GroupOf r 4) V, PlaceContinuous κ.toRingHom π →
    π.IsSemisimpleRepresentation → ∀ z : V,
    diff π (lift μ (diff (discrete π) z)) = diff π z

theorem basic_of_system (κ : ℂ ≃+* PadicAlgCl ℓ) (h : Hodge.Weighted.System μ V) :
    Basic κ μ V := by
  refine ⟨fun π c s b _ => h.start _ ((discrete_ss c).mp s) (restrict b _),?_⟩
  intro π c s z
  have u (w : V) : PlaceContinuous κ.toRingHom (diff π w) :=
    (c.map (LinearMap.applyₗ w)).sub (.const w)
  exact funext ((u _).dense_ext (u _) (incl_dense _)
    (congrFun (h.norm _ ((discrete_ss c).mp s) z).solve))

theorem Basic.push (h : Basic κ μ V) (a : Aligned f δ) :
    Basic κ (Move.push κ δ μ) V := by
  constructor
  · intro π c s b e x
    rw [push_lift κ δ μ e]
    have j := h.start (π.comp δ.toMonoidHom) (c.comp δ.continuous)
      ((ss_onto π a.surj).mpr s) (restrict b _) (e.comp δ.continuous)
    let w := lift μ (fun z => b (δ (External.Companion.incl _ z)))
    change diff π w (δ (External.Companion.incl _ (Four.zero r))) =
      b (δ (External.Companion.incl _ (Four.zero r))) at j
    rw [a.first] at j
    exact j
  intro π c s z
  have v : PlaceContinuous κ.toRingHom (diff π z) := (c.map (LinearMap.applyₗ z)).sub (.const z)
  change diff π (lift _ (fun x => diff π z (External.Companion.incl _ x))) = _
  rw [push_lift κ δ μ v]
  have j := h.solve (π.comp δ.toMonoidHom) (c.comp δ.continuous) ((ss_onto π a.surj).mpr s) z
  funext y
  obtain ⟨w,rfl⟩ := a.surj y
  exact congrFun j w

end Move

end Association

end CatLib.Frobenius.Growth
