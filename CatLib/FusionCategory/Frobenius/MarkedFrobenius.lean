/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:58:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticSquare

/-! # An open group and its quotient with prescribed meridian powers

Starting with an action on the prime-to-p completion, build the map
on geometric and arithmetic groups, over every extension of the field
of constants. The meridians on the open group retain their marking.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G : Type} [Group G] {p r e : ℕ} {S : Set G}

structure MarkedFrobenius (S : Set G) (r p : ℕ) where
  openAction : primeCompletion G p ≃ₜ* primeCompletion G p
  quotientAction : primePowerGroup S r p ≃ₜ* primePowerGroup S r p
  projection : primeCompletion G p →* primePowerGroup S r p
  continuous : Continuous projection
  onto : Function.Surjective projection
  marking : ∀ x, projection (mark G p x) = markPower S r p x
  kernel : PowerKernel projection (mark G p '' S) r
  commutes : ∀ x, projection (openAction x) = quotientAction (projection x)
  disks : MeridianAction openAction (mark G p '' S) p

namespace MarkedFrobenius

theorem exists_of_action (hp : p.Prime) (r : ℕ)
    {φ : primeCompletion G p ≃ₜ* primeCompletion G p}
    (f : MeridianAction φ (mark G p '' S) p) :
    ∃ M : MarkedFrobenius S r p, M.openAction = φ := by
  obtain ⟨s,c,u,t,k⟩ := primePowerQuotient hp S r
  obtain ⟨ψ,h⟩ := k.descend c u (primeToGroup_away hp) (d := 1) (by simpa using f)
  exact ⟨⟨φ,ψ,s,c,u,t,k,fun x => (h x).symm,f⟩,rfl⟩

variable (M : MarkedFrobenius S r p)

theorem quotient_disks : MeridianAction M.quotientAction (markPower S r p '' S) p := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,hb⟩ := M.disks _ ⟨x,hx,rfl⟩
  exact ⟨M.projection b,by rw [← M.marking,← M.commutes,hb,map_mul,map_mul,map_inv,map_pow]⟩

variable (e) in
abbrev OpenAction := ArithmeticAction (frobeniusPower M.openAction e)

variable (e) in
abbrev QuotientAction := ArithmeticAction (frobeniusPower M.quotientAction e)

theorem actions [Group.FG G] (e : ℕ) :
    Nonempty (M.OpenAction e) ∧ Nonempty (M.QuotientAction e) :=
  ⟨ArithmeticAction.exists_of_dense _ (mark_dense G p) _,
    ArithmeticAction.exists_of_dense _ (markPower_dense S r p) _⟩

variable (A : M.OpenAction e) (U : M.QuotientAction e)

def push : A.Total →* U.Total :=
  A.induced U M.continuous (commute_power M.commutes e)

theorem square : FrobeniusMap A.embed U.embed M.projection (M.push A U) :=
  A.square U _ _ M.onto

theorem push_lift : M.push A U A.lift = U.lift :=
  A.induced_lift U _ _

theorem boundary :
    A.inclusion.Peripheral A.lift (mark G p '' S) (p^e) :=
  A.peripheral (M.disks.iterate e)

theorem boundary_action (x : primeCompletion G p) :
    A.inclusion.action A.lift x = frobeniusPower M.openAction e x := by
  apply A.inclusion.injective
  rw [A.inclusion.conjugate,A.conjugate]

end MarkedFrobenius

/-- A continuous procyclic action is determined by Frobenius. -/
theorem ArithmeticAction.unique {B : Type} [Group B] [TopologicalSpace B] [T2Space B]
    {φ : B ≃ₜ* B} (A U : ArithmeticAction φ) : A = U := by
  have e : A.act = U.act := MonoidHom.ext fun z => MulEquiv.ext fun x =>
    A.compatible U (s := MonoidHom.id B) continuous_id (fun _ => rfl) z x
  cases A
  cases U
  dsimp at e
  congr

end CatLib.Frobenius.External.Companion
