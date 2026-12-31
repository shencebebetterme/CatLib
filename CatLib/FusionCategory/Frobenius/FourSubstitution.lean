/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:04:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExceptionalCharacters
public import CatLib.FusionCategory.Frobenius.UniformChambers

/-! # The same four-point substitution at every marked turn -/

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
def loops (r : ℕ) : FreePair →ₜ* GroupOf r 4 :=
  evaluate (External.Companion.incl _ (Four.zero r)) (External.Companion.incl _ (Four.one r))

theorem onto (r : ℕ) : Surjective (loops r) := by
  intro x
  change x ∈ Set.range (loops r)
  refine (incl_dense _).induction_on x (isCompact_range (loops r).continuous).isClosed ?_
  intro z
  obtain ⟨w,rfl⟩ := Primitive.loops_onto r z
  exact ⟨External.Companion.incl _ w, Primitive.from_loops
    (p := External.Companion.incl (Ordered r 4)) rfl rfl w⟩

def extend (q : Ordered r 4 →* Ordered r n) : GroupOf r 4 →ₜ* GroupOf r n :=
  (extend_compact ((External.Companion.incl (Ordered r n)).comp q)).choose

theorem extend_incl (q : Ordered r 4 →* Ordered r n) (z : Ordered r 4) :
    extend q (External.Companion.incl _ z) = External.Companion.incl _ (q z) :=
  (extend_compact ((External.Companion.incl (Ordered r n)).comp q)).choose_spec z

theorem extend_loops (q : Ordered r 4 →* Ordered r n) (z : FreePair) :
    extend q (loops r z) = evaluate (External.Companion.incl _ (q (Four.zero r)))
      (External.Companion.incl _ (q (Four.one r))) z := by
  rw [loops, evaluate_map, extend_incl, extend_incl]

structure Aligned (f : FreePair) (δ : GroupOf r 4 →ₜ* GroupOf r 4) : Prop where
  surj : Surjective δ
  words : ∀ z, δ (loops r z) = loops r (Primitive.forward f z)

theorem Aligned.first (a : Aligned f δ) :
    δ (External.Companion.incl _ (Four.zero r)) = External.Companion.incl _ (Four.zero r) := by
  simpa only [loops,Primitive.forward,evaluate_first] using a.words Growth.first

open ArtinBraid Disk BraidPadding in
theorem axes (r : ℕ) :
    meridian r 4 1 3 = Four.zero r ∧ meridian r 4 2 4 = Four.one r := by
  constructor <;> apply congrArg (projection r (endpointPerm 4).ker) <;> apply Subtype.ext
  · rw [band_val,Double.arc]
    exact Disk.Intervals.twist_two (s := strand 4) 1
  rw [band_val,Double.arc]
  exact Disk.Intervals.twist_two (s := strand 4) 0

theorem aligned {D : Pencil.Chart Growth.first (GroupOf r 4)}
    (t : Testing κ p r 4 D f δ) :
    ∃ α : GroupOf r 4 →ₜ* GroupOf r 4, Aligned f α := by
  obtain ⟨g,h,_,e⟩ := t.coherent.reaches (a := 1) (b := 2) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide)
  let α : GroupOf r 4 →ₜ* GroupOf r 4 :=
    ⟨(MulAut.conj g).toMonoidHom.comp δ.toMonoidHom,
      (continuous_const.mul δ.continuous).mul continuous_const⟩
  refine ⟨α,(MulAut.conj g).surjective.comp t.onto,fun z => ?_⟩
  have s := (e.turn t).action δ.continuous z
  rw [(axes r).1,(axes r).2] at s
  change g * δ (loops r z) = loops r (Primitive.forward f z) * g at s
  change g * δ (loops r z) * g⁻¹ = _
  rw [s,mul_inv_cancel_right]

theorem intertwines (a : Aligned f δ) (q : Ordered r 4 →* Ordered r n)
    {g h : GroupOf r n}
    (t : Primitive.Turn σ.toMonoidHom f g h (External.Companion.incl _ (q (Four.zero r)))
      (External.Companion.incl _ (q (Four.one r)))) (z : GroupOf r 4) :
    g * σ (extend q z) = extend q (δ z) * g := by
  obtain ⟨u,rfl⟩ := onto r z
  rw [a.words,extend_loops,extend_loops]
  exact t.action σ.continuous u

end Move

end Association

end CatLib.Frobenius.Growth
