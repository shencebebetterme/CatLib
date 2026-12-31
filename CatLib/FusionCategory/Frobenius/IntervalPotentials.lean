/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:05:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedSteps
public import CatLib.FusionCategory.Frobenius.AdicCocycles

/-! # A system of simultaneous primitives at every reachable tree -/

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

open Sphere Boundary groupCohomology
variable {g h : GroupOf r n}

variable {J : Type} [Group J] {S : Hodge.FourForms V r}

def View (S : Hodge.FourForms V r) (τ : Representation ℂ J V)
    (z : cocycles₁ (Rep.of τ)) (X Y : J) (v : V) : Prop :=
  ∃ l : Ordered r 4 →* J, l (Four.zero r) = X ∧ l (Four.one r) = Y ∧
    ∃ s : Representation.IsSemisimpleRepresentation (τ.comp l),
      (S.form (τ.comp l) s).value (restrict z l) = v

section
variable {τ : Representation ℂ J V} {z : cocycles₁ (Rep.of τ)} {X Y : J} {v : V}

theorem View.reverse (e : View S τ z X Y v) : View S τ z Y X (-v) := by
  obtain ⟨l,rfl,rfl,s,a⟩ := e
  let p := l.comp (Four.turnPair r)
  have t : Representation.IsSemisimpleRepresentation (τ.comp p) :=
    Four.ss_reverse (fun _ : Unit => τ.comp l) () s
  refine ⟨p,congrArg l (Four.turnPair_endpoints r).1,congrArg l (Four.turnPair_endpoints r).2,t,?_⟩
  have m := S.swap (τ.comp l) (τ.comp p) s t LinearMap.id (fun _ _ => rfl)
    (restrict z l) (restrict z p) ⟨0,fun _ => by
      rw [map_zero,sub_zero]; exact sub_self _⟩ false true 1
  rw [map_one] at m
  refine m.symm.trans ?_
  rw [← a]
  exact eq_neg_of_add_eq_zero_left ((S.form _ s).toIntegral.opposite true false (restrict z l))

theorem View.zero (e : View S τ z X Y v)
    (w : V) (x : τ X w - w = z X) (y : τ Y w - w = z Y) : v = 0 := by
  obtain ⟨l,rfl,rfl,s,a⟩ := e
  have k : H1π _ (restrict z l) = 0 := by
    apply (H1π_eq_zero_iff _).mpr
    refine ⟨w,?_⟩
    exact funext (Hodge.Weighted.Sends.all (σ := τ.comp l)
      (b := restrict z l) (L := LinearMap.id) (z := w)
      ⟨x.symm,y.symm⟩ ⟨fun _ => rfl,fun _ => rfl⟩ · |>.symm)
  rw [← a]
  exact (S.form _ s).exact_zero _ k _ _ _

end

/-- The single potential simultaneously determines the restrictions to
four-point curves and primitives for their boundary twists. -/
structure Potential (S : Hodge.FourForms V r) (f : FreePair)
    (τ : Representation ℂ (Ordered r n) V) (z : cocycles₁ (Rep.of τ))
    (v : GroupOf r n → V) : Prop where
  fixed : ∀ {g i j}, Reach (ordered r n) f g → i ≤ j → j ≤ n →
    Fixes (ordered r n) f i j g →
    τ (meridian r n i j) (v g) - v g = z (meridian r n i j)
  along : ∀ {a b c d g h}, Reach (ordered r n) f g → Step (ordered r n) f a b c d g h →
    View S τ z (meridian r n a c) (meridian r n b d) (v g - v h)

structure Compatible (S : Hodge.FourForms V r) (f : FreePair)
    (τ : Representation ℂ (Ordered r n) V) : Prop where
  semi : τ.IsSemisimpleRepresentation
  coherent : Coherent (ordered r n) f
  lifts : ∀ z : cocycles₁ (Rep.of τ), ∃ v, Potential S f τ z v

end Association

end CatLib.Frobenius.Growth
