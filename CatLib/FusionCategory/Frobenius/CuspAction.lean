/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:23:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CuspCenter

/-! # Semilinear automorphisms of a marked cover -/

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


variable {q : ℕ} {α : RingAut N} {s : V →+* V}


/-- The power q is one in the geometric case. -/
structure Acts (x : N) (α : RingAut N) (s : V →+* V) (q : ℕ) : Prop where
  fixes : α x = x
  onScalars : ∀ c, α (scalar V N c) = scalar V N (s c)
  positive : 0 < q
  reduces : ∀ c, residue V (s c) = residue V c ^ q

namespace Acts

variable (a : Acts x α s q)
include a

theorem coord (c : Coord x t) : Acts t α s q := by
  refine ⟨?_,a.onScalars,a.positive,a.reduces⟩
  cases c
  · exact a.fixes
  · rw [map_sub,map_one,a.fixes]
  rw [map_inv₀,a.fixes]

theorem polynomial (f : MvPolynomial Unit V) :
    α (atVars V (pt x) f) = atVars V (pt x) (MvPolynomial.map s f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [map_C,atVars,eval₂Hom_C,eval₂Hom_C]
    exact a.onScalars c
  | add f g e t => rw [map_add,map_add,e,t,map_add,map_add]
  | mul_X f i h =>
    rw [map_mul,map_mul,h,map_mul,map_X,map_mul,atVars,eval₂Hom_X']
    exact congrArg (_ * ·) a.fixes

theorem moves (gauss : Gauss V W (pt x)) (m : t ∈ fixedField k (pt x)) (e : t ∈ W) :
    α t ∈ W := by
  obtain ⟨u,d,n,v⟩ := gauss.fraction m e
  have h : W.valuation (α (atVars V (pt x) d)) = 1 := by
    rw [a.polynomial]
    apply gauss.norm_one
    intro eq
    apply n.not_lt
    apply (gauss.small d).mpr
    ext i
    have z := congrArg (fun f : MvPolynomial Unit (ResidueField V) => f.coeff i) eq
    simp only [coeff_map,AddMonoidAlgebra.coeff_zero,a.reduces] at z ⊢
    exact eq_zero_of_pow_eq_zero z
  have f := congrArg α v
  rw [map_mul,a.polynomial u] at f
  have b := (W.valuation_le_one_iff _).mpr (gauss.integral (MvPolynomial.map s u))
  rwa [← f,map_mul,h,mul_one,W.valuation_le_one_iff] at b

theorem stable [Finite G] (gal : Over ρ (fixedField k (pt x)))
    (gauss : Gauss V W (pt x)) (st : Stable ρ W.toSubring) (z : N) (m : z ∈ W) :
    α z ∈ W := by
  let D := W.toSubring ⊓ invariants ρ
  have : Finite st.action.range := Finite.of_surjective _ st.action.rangeRestrict_surjective
  have h : D ≤ (W.comap α.toRingHom).toSubring :=
    fun x b => a.moves gauss ((gal.fixed x).mp b.2) b.1
  exact int_le h (st.integral inf_le_left rfl m)

theorem chart_move : chart V x x ≤ (chart V x x).comap α.toRingHom := by
  refine chart_le (fun c => ?_) ?_ ?_
  · change α (scalar V N c) ∈ chart V x x
    rw [a.onScalars]; exact scalar_mem _ _ _ _
  · change α x ∈ chart V x x
    rw [a.fixes]; exact coord_mem _ _ _
  change α (1-x)⁻¹ ∈ chart V x x
  rw [map_inv₀,map_sub,map_one,a.fixes]
  exact inv_coord_mem _ _ _

theorem integral_move (z) (m : z ∈ integralRing (chart V x x)) :
    α z ∈ integralRing (chart V x x) := by
  let D := chart V x x
  let e := (α.toRingHom.comp D.subtype).codRestrict D (fun a' => a.chart_move a'.2)
  exact RingHom.IsIntegralElem.of_comp (f := e) (g := D.subtype)
    ((show D.subtype.IsIntegralElem z from m).map α.toRingHom)

end Acts

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
