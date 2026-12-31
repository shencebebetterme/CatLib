/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:33:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeCoordinates

/-! # Kummer charts for the marked line -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


def chart (V : ValuationSubring k) (y t : N) : Subring N :=
  poly (scalar V N) (pt y) ⊔ Subring.closure {(1-t)⁻¹}

theorem chart_le {D : Subring N} (sc : ∀ c, scalar V N c ∈ D)
    (a : y ∈ D) (b : (1-t)⁻¹ ∈ D) : chart V y t ≤ D :=
  sup_le (poly_le sc (fun _ => a)) (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr b))

theorem scalar_mem (V : ValuationSubring k) (y t : N) (c : V) :
    scalar V N c ∈ chart V y t :=
  (show poly (scalar V N) (pt y) ≤ chart V y t from le_sup_left) (poly_scalar _ _ _)

theorem coord_mem (V : ValuationSubring k) (y t : N) : y ∈ chart V y t :=
  (show poly (scalar V N) (pt y) ≤ chart V y t from le_sup_left) (poly_coord _ _ ())

theorem inv_coord_mem (V : ValuationSubring k) (y t : N) : (1-t)⁻¹ ∈ chart V y t :=
  (show Subring.closure {(1-t)⁻¹} ≤ chart V y t from le_sup_right)
    (Subring.subset_closure (mem_singleton _))

theorem chart_below (sc : ∀ c, scalar V N c ∈ U) (a : t ∈ U) (b : U.valuation (1-t) = 1) :
    chart V t t ≤ U.toSubring := by
  apply chart_le sc a
  change _ ∈ U
  rw [← U.valuation_le_one_iff,map_inv₀,b,inv_one]

theorem chart_fixed (gal : Over ρ (fixedField k (pt t))) (V : ValuationSubring k) :
    chart V t t ≤ invariants ρ := by
  have h := (gal.fixed t).mpr (adjoin k t)
  refine chart_le (fun c => gal.constants c.val) h ?_
  intro g
  rw [map_inv₀,map_sub,map_one,h g]

theorem chart_sub (root : y ^ m = t) (V : ValuationSubring k) :
    chart V t t ≤ chart V y t :=
  chart_le (scalar_mem _ _ _) (root ▸ (chart V y t).pow_mem (coord_mem V y t) m)
    (inv_coord_mem _ _ _)

theorem chart_int (root : y ^ m = t) (pos : 0 < m) (V : ValuationSubring k) :
    chart V y t ≤ integralRing (chart V t t) := by
  refine chart_le (fun c => base_int (scalar_mem V t t c)) ?_ (base_int (inv_coord_mem V t t))
  exact IsIntegral.of_pow pos (show IsIntegral (chart V t t) (y^m) by
    rw [root]; exact base_int (coord_mem V t t))

def away (V : ValuationSubring k) (m : ℕ) : MvPolynomial Unit V := 1 - X () ^ m

theorem value_away (root : y ^ m = t) (V : ValuationSubring k) :
    atVars V (pt y) (away V m) = 1-t := by
  rw [away,map_sub,map_one,map_pow,atVars,eval₂Hom_X']
  exact congrArg (1-·) root

theorem chart_params (h : Transcendental k t) (root : y ^ m = t) (p : 0 < m)
    (V : ValuationSubring k) :
    Parameters (scalar V N) (pt y) (chart V y t) (away V m) := by
  have i : AlgebraicIndependent k (pt y) := roots_independent p (by
    rw [show pt y ^ m = pt t from funext fun _ => root]; exact ind h)
  let P := poly (scalar V N) (pt y)
  have n : 1-t ≠ 0 := fun e => h (by rw [← sub_eq_zero.mp e]; exact isAlgebraic_one)
  let d := Units.mk0 (1-t) n
  have mem : d.val ∈ P := ⟨away V m,value_away root V⟩
  refine ⟨atVars_inj _ i,le_sup_left,d,(value_away root V).symm,le_sup_left,mem,
    inv_coord_mem V y t,?_⟩
  have le : P ≤ powers P d mem := fun a w => ⟨0,by simpa⟩
  exact chart_le (fun c => le (poly_scalar _ _ c)) (le (poly_coord _ _ ()))
    (show (1-t)⁻¹ ∈ powers P d mem from ⟨1,by
      change (1-t)^1 * (1-t)⁻¹ ∈ P; rw [pow_one,mul_inv_cancel₀ n]; exact P.one_mem⟩)

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
