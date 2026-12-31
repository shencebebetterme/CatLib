/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:22:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VerticalDivisibility

/-! # Specializing a chosen point of a Kummer chart -/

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


open ValuedDescent

variable {D : Subring N}

/-- Evaluate a section horizontally, retaining its value in the valuation
ring of the constants. This data determines both its reductions. -/
structure Cusp (V : ValuationSubring k) (U : ValuationSubring N) (D : Subring N) where
  eval : D →+* V
  small : ∀ x, U.valuation (x.val - scalar V N (eval x)) < 1

theorem Cusp.constant (a : Cusp V U D) (h : constants k U)
    (c : V) (x : D) (e : x.val = scalar V N c) : a.eval x = c := by
  have s := a.small x
  rw [e,← map_sub] at s
  by_contra ne
  exact s.ne (h.val (a := (c - a.eval x : V).val)
    (fun z => ne (sub_eq_zero.mp (Subtype.ext z)).symm))

def Cusp.special (a : Cusp V U D) := (residue V).comp a.eval

theorem Cusp.factor [Finite G] [IsAlgClosed k] {J : Type} {z : J → N} {b : MvPolynomial J V}
    (a : Cusp V U (integralRing D)) (h : constants k U)
    (d : Tests V z ρ D b W) (st : Stable ρ W.toSubring) :
    RingHom.ker (reduce (int_le d.below)) ≤ RingHom.ker a.special :=
  lift_reduction d st a.special (fun c x e => congrArg (residue V) (a.constant h c x e))

theorem cusp_exists [Finite G] [IsAlgClosed k] (gal : Over ρ (fixedField k (pt t)))
    (h : constants k U) (small : U.valuation t < 1) (v : U.valuation y < 1)
    (V : ValuationSubring k) : Nonempty (Cusp V U (integralRing (chart V y t))) := by
  let e := RingEquiv.ofBijective h.map ⟨h.map.injective,h.all_residues small gal⟩
  let B := V.comap e.symm.toRingHom
  let O := refineAt U B
  have const (a : V) : scalar V N a ∈ O :=
    (refineAt_mem U B ⟨_,h a.val⟩).mpr
      (show e.symm (e a.val) ∈ V by rw [e.symm_apply_apply]; exact a.2)
  have nt : 1-t ≠ 0 := U.valuation.ne_zero_iff.mp (by
    rw [U.valuation.map_one_sub_of_lt small]; exact one_ne_zero)
  have inv : (1-t)⁻¹ ∈ O := by
    have w : t/(1-t) ∈ O := small_refineAt U B (by
      rw [map_div₀,U.valuation.map_one_sub_of_lt small,div_one]; exact small)
    have z : (1-t)⁻¹ = 1 + t/(1-t) := by
      rw [← one_div,← sub_eq_iff_eq_add,div_sub_div_same,div_self nt]
    rw [z]; exact O.toSubring.add_mem O.one_mem w
  let D := integralRing (chart V y t)
  have m : D ≤ O.toSubring := int_le (chart_le const (small_refineAt U B v) inv)
  let f : D →+* ResidueField U := reduce (m.trans (show O.toSubring ≤ U.toSubring from finer U B))
  let l : D →+* V := (e.symm.toRingHom.comp f).codRestrict V.toSubring fun a =>
    (refineAt_mem U B ⟨_,finer U B (m a.2)⟩).mp (m a.2)
  refine ⟨l,fun a => ?_⟩
  have eq : f a = h.map (l a).val := (e.apply_symm_apply (f a)).symm
  rw [← sub_eq_zero] at eq
  let c : U := ⟨_,finer U B (m a.2)⟩
  let b : U := ⟨_,h (l a).val⟩
  exact (U.valuation_lt_one_iff (c-b)).mp ((residue_eq_zero_iff _).mp ((map_sub _ _ _).trans eq))

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
