/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:04:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourSubstitution

/-! # One frame per flag for all ten directed edges -/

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

variable {D₅ : Pencil.Chart Growth.first (GroupOf r 5)} {σ₅ : GroupOf r 5 →ₜ* GroupOf r 5}

def FiveTurns (σ : GroupOf r 5 →ₜ* GroupOf r 5) (f : FreePair) (m : Flag → GroupOf r 5) :=
  ∀ e : Side, Primitive.Turn σ.toMonoidHom f (m (Weighted.first e)) (m (last e))
    (External.Companion.incl _ (x r e)) (External.Companion.incl _ (y r e))

open Hodge.Polygon in
theorem five_turns (t : Testing κ p r 5 D₅ f σ₅) : ∃ m, FiveTurns σ₅ f m := by
  obtain ⟨a,b,c,d,s,k⟩ := t.coherent.walk (a := 1) (b := 2) (c := 3) (d := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  let m := atFlag a b c d s
  have j (i : Fin 5) : Primitive.Turn σ₅.toMonoidHom f
      (m (Weighted.first (fiveSides i))) (m (last (fiveSides i)))
      (External.Companion.incl _ (x r (fiveSides i)))
      (External.Companion.incl _ (y r (fiveSides i))) := by
    fin_cases i
    · exact (k.fourth.turn t).rev t.flip
    · exact (k.second.turn t).rev t.flip
    · exact (k.fifth.turn t).rev t.flip
    · exact (k.first.turn t).rev t.flip
    exact k.third.turn t
  refine ⟨m,fun e => ?_⟩
  obtain ⟨⟨i,(_|_)⟩,rfl⟩ := directed_onto e
  · exact j i
  exact (j i).rev t.flip

theorem FiveTurns.side {m : Flag → GroupOf r 5} (t : FiveTurns σ₅ f m) (e : Side) :
    Primitive.Turn σ₅.toMonoidHom f (m (Weighted.first e)) (m (last e))
      (External.Companion.incl _ (Weighted.side r e (Four.zero r)))
      (External.Companion.incl _ (Weighted.side r e (Four.one r))) := by
  rw [(endpoints r e).1,(endpoints r e).2]
  exact t e

theorem FiveTurns.opposite {m : Flag → GroupOf r 5} (t : FiveTurns σ₅ f m)
    (flip : evaluate Growth.second Growth.first f = f⁻¹) (e : Side) :
    let q := (Weighted.side r e).comp (Four.turnPair r)
    Primitive.Turn σ₅.toMonoidHom f (m (last e)) (m (Weighted.first e))
      (External.Companion.incl _ (q (Four.zero r))) (External.Companion.incl _ (q (Four.one r))) := by
  simp only [MonoidHom.comp_apply,(Four.turnPair_endpoints r).1,(Four.turnPair_endpoints r).2]
  exact (t.side e).rev flip

end Move

end Association

end CatLib.Frobenius.Growth
