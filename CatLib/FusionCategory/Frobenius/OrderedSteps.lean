/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:04:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveFrames
public import CatLib.FusionCategory.Frobenius.CocycleWeights
public import CatLib.FusionCategory.Frobenius.RotationPeriods
public import CatLib.FusionCategory.Frobenius.OrderedEdge

/-! # Each reachable step is a marked four-point period -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Spectrum Pencil
variable {n a b c d e i j r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
  {D : Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
  {ρ : Representation ℂ (GroupOf r n) V}

open Sphere
variable {g h : GroupOf r n}

theorem discrete_pair (r : ℕ) (ab : a < b) (bc : b < c) (cd : c < d) (dn : d ≤ n) :
    ∃ l : Ordered r 4 →* Ordered r n,
      l (Four.zero r) = meridian r n a c ∧ l (Four.one r) = meridian r n b d := by
  apply (Four.triangle_iff r _ _).mpr
  refine ⟨meridian_order ..,meridian_order ..,?_⟩
  have t : (meridian r n b d * meridian r n a c) ^ r = 1 :=
    Hodge.Packets.between_overlap r (by omega) (by omega) (by omega) (by omega)
  let x := meridian r n a c
  have z := congrArg (MulAut.conj x) t
  rw [map_pow,map_one,MulAut.conj_apply,mul_assoc x,mul_inv_cancel_right] at z
  exact z

theorem Fixes.moves (l : Fixes (ordered r n) f i j g) (t : Testing κ p r n D f σ)
    (ij : i ≤ j) (jn : j ≤ n) :
    Primitive.moves σ.toMonoidHom g ((ordered r n).t i j) ((ordered r n).t i j) := by
  let P := split (ordered r n) f 0 i j
  let x := (ordered r n).t i j
  have e : P * σ x = x * P := t.moves _ _ ij jn
  have q : x * (g * P⁻¹) = g * P⁻¹ * x := l
  change g * σ x = x * g
  calc
    _ = g * P⁻¹ * (P * σ x) := by group
    _ = _ := by rw [e,← mul_assoc,← q,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]

theorem Reach.pure [FiniteDimensional ℂ V] (e : Reach (ordered r n) f g)
    (w : Controls κ p ρ f) (k : Framed ρ f U) (u : radial U = 1) :
    radial (ρ g * U) = 1 := by
  induction e with
  | one => rw [map_one,one_mul,u]
  | next _ s ih => exact (w.adjacent k s.ab s.bc s.cd s.dn s.start s.finish s.move).trans ih

theorem Step.turn (e : Step (ordered r n) f a b c d g h) (t : Testing κ p r n D f σ) :
    Primitive.Turn σ.toMonoidHom f g h (External.Companion.incl _ (meridian r n a c)) (External.Companion.incl _ (meridian r n b d)) := by
  rw [← ordered_t,← ordered_t]
  exact ⟨e.start.moves t (e.ab.trans e.bc).le (e.cd.le.trans e.dn),
    e.finish.moves t (e.bc.trans e.cd).le e.dn,e.move⟩

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem span_discrete {J : Type} [Group J] {τ : Representation ℂ (completion J) V}
    (c : PlaceContinuous κ.toRingHom τ) :
    Submodule.span ℂ (range τ) = Submodule.span ℂ (range (τ.comp (External.Companion.incl J))) := by
  apply le_antisymm _ (Submodule.span_mono (range_comp_subset_range _ _))
  let Z := Submodule.span ℂ (range (τ.comp (External.Companion.incl J)))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero Z).mp
  refine (c.map Z.mkQ).dense_ext (.const 0) (incl_dense _) ?_ g
  intro j
  exact (Submodule.Quotient.mk_eq_zero Z).mpr (Submodule.subset_span ⟨j,rfl⟩)

theorem discrete_ss {J : Type} [Group J] {τ : Representation ℂ (completion J) V}
    (c : PlaceContinuous κ.toRingHom τ) :
    τ.IsSemisimpleRepresentation ↔ Representation.IsSemisimpleRepresentation (τ.comp (External.Companion.incl J)) := by
  rw [semisimple_iff_trace_separates,span_discrete c,← semisimple_iff_trace_separates]

theorem at_pair (w : Controls κ p ρ f)
    (ab : a < b) (bc : b < c) (cd : c < d) (dn : d ≤ n)
    {l : Ordered r 4 →* Ordered r n}
    (x : l (Four.zero r) = meridian r n a c) (y : l (Four.one r) = meridian r n b d) :
    Representation.IsSemisimpleRepresentation (ρ.comp ((External.Companion.incl _).comp l)) := by
  let τ := pair ρ ((ordered r n).t a c) ((ordered r n).t b d)
  have cτ : PlaceContinuous κ.toRingHom τ := w.cont.comp (evaluate _ _).continuous
  have m := (discrete_ss cτ).mp (w.pairs ab bc cd dn)
  let j := (External.Companion.incl (Ordered r n)).comp l
  have e : τ.comp (External.Companion.incl _) = (ρ.comp j).comp (Coordinates.loops r) := by
    apply MonoidHom.ext
    intro z
    exact congrArg ρ (Primitive.from_loops (p := j) (x := (ordered r n).t a c)
      (y := (ordered r n).t b d)
      (by rw [MonoidHom.comp_apply,x,ordered_t]) (by rw [MonoidHom.comp_apply,y,ordered_t]) z)
  rw [semisimple_iff_trace_separates,e,show range ((ρ.comp j).comp (Coordinates.loops r)) =
    range (ρ.comp j) from (Primitive.loops_onto r).range_comp (ρ.comp j),← semisimple_iff_trace_separates] at m
  exact m

end Association

end CatLib.Frobenius.Growth
