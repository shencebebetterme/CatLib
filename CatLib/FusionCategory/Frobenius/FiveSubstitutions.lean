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

def onSide (Q : Packets n) (r : ℕ) (e : Side) := Q.edge r e.2

def leftLoop (Q : Packets n) (r : ℕ) (e : Side) := Q.loopAt r e.val.2.1

def rightLoop (Q : Packets n) (r : ℕ) (e : Side) := Q.loopAt r e.val.2.2

def AtCorners [FiniteDimensional ℂ V] (Q : Packets n) (μ : Hodge.Weighted.Weights (Ordered r 4))
    (ρ : Representation ℂ (Ordered r n) V) (b : cocycles₁ (Rep.of ρ)) (u : Flag → V) : Prop :=
  ∀ e : Side, diff ρ (u (Weighted.first e)) (leftLoop Q r e) = b (leftLoop Q r e) ∧
    diff ρ (u (last e)) (rightLoop Q r e) = b (rightLoop Q r e) ∧
    u (Weighted.first e) - u (last e) = lift μ (fun g => b (onSide Q r e g)) -
      lift μ (fun g => b (onSide Q r e (Four.turnPair r g)))

def Turns (Q : Packets n) (σ : GroupOf r n →ₜ* GroupOf r n) (f : FreePair)
    (m : Flag → GroupOf r n) : Prop :=
  ∀ e : Side, Primitive.Turn σ.toMonoidHom f (m (Weighted.first e)) (m (last e))
    (External.Companion.incl _ (leftLoop Q r e)) (External.Companion.incl _ (rightLoop Q r e))

open Hodge.Polygon in
theorem turns (t : Testing κ p r n D f σ) (q : Packets n) : ∃ m, Turns q σ f m := by
  have h₁ := q.ordered (show 0 < 1 by decide)
  have h₂ := q.ordered (show 1 < 2 by decide)
  have h₃ := q.ordered (show 2 < 3 by decide)
  have h₄ := q.ordered (show 3 < 4 by decide)
  have h₅ := q.bound
  obtain ⟨a,b,c,d,k,_,e₁,e₂,e₃,e₄,e₅⟩ := t.coherent.inside
    (e := n-q.cut 4) (a := n-q.cut 3) (b := n-q.cut 2) (c := n-q.cut 1) (d := n-q.cut 0)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  let m := atFlag a b c d k
  have j (i : Fin 5) : Primitive.Turn σ.toMonoidHom f
      (m (Weighted.first (fiveSides i))) (m (last (fiveSides i)))
      (External.Companion.incl _ (leftLoop q r (fiveSides i)))
      (External.Companion.incl _ (rightLoop q r (fiveSides i))) := by
    have v₀ := (e₄.turn t).rev t.flip
    have v₁ := (e₂.turn t).rev t.flip
    have v₂ := (e₅.turn t).rev t.flip
    have v₃ := (e₁.turn t).rev t.flip
    have v₄ := e₃.turn t
    simp only [meridian,band,Nat.sub_sub_self (q.le _)] at v₀ v₁ v₂ v₃ v₄
    fin_cases i
    · exact v₀
    · exact v₁
    · exact v₂
    · exact v₃
    exact v₄
  refine ⟨m,fun e => ?_⟩
  obtain ⟨⟨i,(_|_)⟩,rfl⟩ := directed_onto e
  · exact j i
  exact (j i).rev t.flip

theorem Turns.side {Q : Packets n} {m : Flag → GroupOf r n}
    (t : Turns Q σ f m) (e : Side) :
    Primitive.Turn σ.toMonoidHom f (m (Weighted.first e)) (m (last e))
      (External.Companion.incl _ (onSide Q r e (Four.zero r)))
      (External.Companion.incl _ (onSide Q r e (Four.one r))) := by
  rw [onSide,(Q.endpoints r e.property).1,(Q.endpoints r e.property).2]
  exact t e

variable {D₅ : Pencil.Chart Growth.first (GroupOf r 5)} {σ₅ : GroupOf r 5 →ₜ* GroupOf r 5}

def FiveTurns (σ : GroupOf r 5 →ₜ* GroupOf r 5) (f : FreePair) (m : Flag → GroupOf r 5) :=
  ∀ e : Side, Primitive.Turn σ.toMonoidHom f (m (Weighted.first e)) (m (last e))
    (External.Companion.incl _ (x r e)) (External.Companion.incl _ (y r e))

theorem five_turns (t : Testing κ p r 5 D₅ f σ₅) : ∃ m, FiveTurns σ₅ f m :=
  turns t Five.chart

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
