/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:46:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedPoints
public import CatLib.FusionCategory.Frobenius.ChartAction
public import CatLib.FusionCategory.Frobenius.CurvePowers

/-! # The arithmetic power quotient on the ordered cover

A curve in the ordered chart gives a curve in the colored chart
with the same parameter field and inertia element. Thus the
restriction of the arithmetic map factors through the ordered
group with bounded ramification, independently of its action on
the labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {k L : Type} [Field k] [Field L]
namespace RootFrame
variable {P : NormalExtension (Base w k)} (Y : RootFrame P)

theorem forget_curve {g : Y.extension.G}
    (h : g ∈ Y.extension.curveInertia (orderedDivisor w k)) :
    Y.forget g ∈ P.curveInertia (divisor w k) := by
  obtain ⟨K,f,u,x,y,v,a,nz,e,r,z,i,act⟩ := h
  refine ⟨K,f,u,x.comp (coefficientMap w k),y,v,a,nz,fun b => ?_,r,z,i,act⟩
  have eq := DFunLike.congr_fun Y.over_base b
  exact (congrArg y eq.symm).trans (e _)

theorem ordered_mem (g : Y.extension.G) : Y.forget g ∈ Y.perm.ker := by
  rw [← Y.forget_range]
  exact ⟨g,rfl⟩

theorem exponent (g : P.G) : g^n.factorial ∈ Y.perm.ker :=
  Y.forget_range ▸ Y.ordered_power g

variable [Finite k] {C : Constants P k} {r : ℕ}
    {X : OpenChart C (divisor w k)}
    {φ : X.quotient Y.perm.ker r ≃ₜ* X.quotient Y.perm.ker r}
    (Z : X.Action Y.perm.ker r φ) (U : ArithmeticAction φ)

theorem ordered_orders :
    Y.extension.CurveOrders (orderedDivisor w k) ((Z.j U).comp (X.π.comp Y.forget)) r := by
  intro b hb
  obtain ⟨x,hx,e⟩ := X.geometric Y.perm.ker (Y.forget_curve hb) (Y.ordered_mem b)
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,map_pow,map_pow,e,← map_pow]
  exact Z.kills U x hx

theorem ordered_factor {f : Y.extension.Fundamental (orderedDivisor w k) →* X.A}
    (c : Continuous f) (square : ∀ g, f (Y.extension.project _ g) = X.π (Y.forget g)) :
    ∃ j : Y.extension.boundedGroup (orderedDivisor w k) r →* U.Total,
      Continuous j ∧ j.comp (Y.extension.projection _ r) = (Z.j U).comp f := by
  apply CurveOrders.descend _ ((Z.cont U).comp c)
  intro g h
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,square]
  exact Y.ordered_orders Z U _ h

end RootFrame
end CatLib.Frobenius.External.Companion.ColoredCoordinates
