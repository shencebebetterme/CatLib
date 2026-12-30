/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:20:04 +08:00
-/
import integrations.gln.CohomologyTower
import integrations.gln.CurveRigidity
import CatLib.FusionCategory.Frobenius.PowerRigidity

/-! # Ordinary cohomology on a quotient of a punctured curve

The affine curve has its full geometric group. For detection one can
use a quotient, such as the tame group of a punctured projective line.
An injection on geometric first cohomology suffices for the upper bound.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {M H : ProfiniteGrp.{0}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {p t q : ℕ} [Fact p.Prime] [Fact t.Prime]
  {ι : ℂ ≃+* PadicAlgCl t} {l : M →* H} {D : Set H} {z : H}
  {ρ : Representation ℂ H V}

/-- A geometric surjection with the indicated field size and good points. -/
def CurveCover (l : M →* H) (D : Set H) (p q : ℕ) (z : H) : Prop :=
  ∃ (N J : ProfiniteGrp.{0}) (h : N →* J) (s : N →* M) (v : J →* H)
    (C : AffineCurve h p) (P : C.Constants) (b : M),
    FrobeniusMap h l s v ∧ Nat.card C.k = q ∧ z = l b * v (C.map P.lift) ∧ C.Tested (v ⁻¹' D)

theorem CurveCover.bound (N : NormalInclusion l) (ht : t ≠ p) (h : CurveCover l D p q z)
    (c : PlaceContinuous ι.toRingHom ρ) (a : ∀ x ∈ D, PureAt ρ x)
    [FiniteDimensional ℂ (adicH1 ι.toRingHom (pull ρ l))] :
    ∀ w ∈ N.firstRoots c z, (q : ℝ) * ‖w‖^2 ≤ 1 := by
  obtain ⟨B,A,j,u,v,C,P,b,F,card,rfl,tests⟩ := h
  have pure : C.Pure (pull ρ v) := by
    intro w hw g hg
    have e := (a _ (tests w hw g hg)).inv
    change PureAt ρ (v (C.map g⁻¹))⁻¹ at e
    rw [map_inv,map_inv,inv_inv] at e
    exact e
  have e := compact_coefficients (κ := ι) (F.cont c)
  have := C.finite_first F.source ht (F.cont c) e
  have a := P.h1_bound F.source curveTheorems ht (F.cont c) e pure
  rw [card] at a
  rw [N.first_lift]
  exact F.bound_descends c (C.map P.lift) a

end CatLib.Frobenius.Gln
