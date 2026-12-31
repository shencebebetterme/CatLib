/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:08:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SubstitutionNormalization

/-! # The affine effect of passing between two frames -/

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


def Frame (σ : GroupOf r n →ₜ* GroupOf r n) (f : FreePair)
    (q : Ordered r 4 →* Ordered r n) (g h : GroupOf r n) : Prop :=
  Primitive.Turn σ.toMonoidHom f g h (External.Companion.incl _ (q (Four.zero r)))
    (External.Companion.incl _ (q (Four.one r)))

def point (B : cocycles₁ (Rep.of ρ)) (g : GroupOf r n) (v : V) := ρ g v - B g

theorem action (B : cocycles₁ (Rep.of ρ)) (x y : GroupOf r n) :
    B (x*y) = ρ x (B y) + B x := (mem_cocycles₁_iff _).mp B.2 _ _

theorem move_fixed (B : cocycles₁ (Rep.of ρ)) {x y : GroupOf r n} {v : V}
    (m : g*x = y*g) (k : ρ x v - v = B x) :
    ρ y (point B g v) - point B g v = B y := by
  have e := (action B g x).symm.trans ((congrArg B.val m).trans (action B y g))
  rw [← k,map_sub] at e
  unfold point
  rw [map_sub,← End.mul_apply,← map_mul,← m,map_mul,End.mul_apply]
  rw [eq_sub_of_add_eq' e.symm]
  abel

theorem Frame.rel (t : Frame σ f q g h) : h = extend q (loops r f) * g := by
  rw [extend_loops]; exact t.edge

theorem Frame.reverse (t : Frame σ f q g h) (flip : evaluate Growth.second Growth.first f = f⁻¹) :
    Frame σ f (q.comp (Four.turnPair r)) h g := by
  rw [Frame,MonoidHom.comp_apply,MonoidHom.comp_apply,(Four.turnPair_endpoints r).1,
    (Four.turnPair_endpoints r).2]
  exact Primitive.Turn.rev t flip

theorem extend_rev (q : Ordered r 4 →* Ordered r n) :
    extend (q.comp (Four.turnPair r)) = (extend q).comp (extend (Four.turnPair r)) := by
  apply DFunLike.ext
  intro z
  refine (incl_dense _).induction_on z (isClosed_eq (extend _).continuous
    ((extend _).comp (extend _)).continuous) ?_
  intro x
  change _ = extend q (extend (Four.turnPair r) (External.Companion.incl _ x))
  rw [extend_incl,extend_incl,extend_incl,MonoidHom.comp_apply]

abbrev along (ρ : Representation ℂ (GroupOf r n) V) (q : Ordered r 4 →* Ordered r n) :
    Representation ℂ (GroupOf r 4) V := ρ.comp (extend q).toMonoidHom

theorem discrete_along (ρ : Representation ℂ (GroupOf r n) V) (q : Ordered r 4 →* Ordered r n) :
    discrete (along ρ q) = (discrete ρ).comp q :=
  MonoidHom.ext fun x => congrArg ρ (extend_incl q x)

theorem Projects.back (a : Projects (along ρ q) P) :
    Projects (along ρ (q.comp (Four.turnPair r))) P := by
  rw [along,extend_rev]
  exact a.comp (onto_extend (Four.turnPair_surjective r))

theorem Frame.same (t : Frame σ f q g h) (hr : 0 < r)
    (c : PlaceContinuous κ.toRingHom (fun x => (B x : V)))
    (u : Projects (along ρ q) P) : P (B h) = P (B g) := by
  have k := u.kills hr (b := restrict B (extend q).toMonoidHom) (c.comp (extend q).continuous)
    (loops r f)
  rw [t.rel,action,map_add]
  exact (congrArg₂ (· + ·) (u.acts (loops r f) (B g)) k).trans (add_zero _)

end Move

end Association

end CatLib.Frobenius.Growth
