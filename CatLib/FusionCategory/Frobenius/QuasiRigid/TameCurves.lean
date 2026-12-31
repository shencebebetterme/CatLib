/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:10:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.PrimaryRoots
public import CatLib.FusionCategory.Frobenius.CurvePowers
public import CatLib.FusionCategory.Frobenius.TorsionCover

/-! # Tameness tested on curves in an affine open
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Affine.NormalExtension

variable {R A H : Type} [CommRing R] {P : NormalExtension R} {D : R}
    [Group A] [TopologicalSpace A] [Group H] {π : P.G →* A}
    {j : A →* H} {p r : ℕ}

/-- Test pro-p elements in the images of inertia groups. The target
need not carry a topology, so this also applies to complex matrices
viewed at a chosen finite place. -/
def TameCurves (P : NormalExtension R) (D : R) (p : ℕ)
    (π : P.G →* A) (j : A →* H) : Prop :=
  ∀ b ∈ P.curveInertia D, Primary p (π b) → j (π b) = 1

theorem TameCurves.post {U : Type} [Group U] (h : P.TameCurves D p π j) (f : H →* U) :
    P.TameCurves D p π (f.comp j) :=
  fun b m a => by rw [MonoidHom.comp_apply,h b m a,map_one]

variable [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A] [T2Space A]

theorem CurveOrders.tame [TopologicalSpace H] [T2Space H] (h : P.CurveOrders D (j.comp π) r)
    (c : Continuous j) (hp : p.Prime) (away : ¬ p ∣ r) :
    P.TameCurves D p π j := by
  intro g m a
  have hr : 0 < r := Nat.pos_of_ne_zero (fun e => away (e ▸ dvd_zero p))
  exact prime_power_trivial j c ((primary_iff _).mp a) hr
    (hp.coprime_iff_not_dvd.mpr away) (by rw [← map_pow,← map_pow]; exact h g m)

theorem CurveOrders.tame_at {V L : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [NormedField L] [CharZero L]
    {κ : ℂ ≃+* L} {ρ : Representation ℂ A V}
    (h : P.CurveOrders D (ρ.asGroupHom.comp π) r)
    (c : PlaceContinuous κ.toRingHom ρ) (hp : p.Prime) (away : ¬ p ∣ r) :
    P.TameCurves D p π ρ.asGroupHom := by
  intro g m a
  have hr : 0 < r := Nat.pos_of_ne_zero (fun e => away (e ▸ dvd_zero p))
  apply Units.ext
  apply (matrixPlace V κ).injective
  rw [Units.val_one,map_one]
  apply prime_power_trivial ((Units.coeHom _).comp (adicMatrices κ ρ))
    (adicMatrices.cont (κ := κ) c) ((primary_iff _).mp a) hr (hp.coprime_iff_not_dvd.mpr away)
  rw [← map_pow,← map_pow]
  change matrixPlace V κ (ρ (π (g^r))) = 1
  rw [show ρ (π (g^r)) = 1 from congrArg Units.val (h g m),map_one]

end Affine.NormalExtension

end CatLib.Frobenius.External.Companion
