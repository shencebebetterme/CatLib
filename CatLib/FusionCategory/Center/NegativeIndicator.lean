/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:31:17 +08:00
-/
module

public import CatLib.FusionCategory.Center.NegativeInvolutionRows
public import CatLib.FusionCategory.Center.IndicatorColumn

/-! # Indicator signs under a negative central involution

The two lifts in the sphericalization have opposite indicators. We
derive this by reindexing the center's second moment, using equality of
the squared twists and the change of sign of the vacuum column. See
Palcoux, *Grothendieck rings of rank 5*, §5.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.NegativeCentralInvolution
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit Restriction
open scoped Classical ComplexConjugate MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {p : PivotalStructure C} (hs : p.IsSpherical) (Z : NegativeCentralInvolution p)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ (r)
local notation "S" => centerNormalizedS p (r)
local notation "unit" => (fusionUnitClass (C := Center C) ℂ)
local notation "J" => tensorSimplePerm (obj Z) (square Z)
local notation "ε" => Functor.mapIso (Center.forget C) (square Z)

omit [Fintype (SimpleClass C)] in
theorem sign_coeff (b : L) (i : I) :
    coeff (J b) (tensorSimplePerm Z.obj.1 (ε) i) = coeff b i := by
  let e := (Center.forget C).mapIso (tensorSimplePermRep Z.obj Z.square b)
  exact (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq.trans
    (tensorSimplePerm_multiplicity Z.obj.1 (ε) i b.rep.1)

include hs in
theorem sign_indicator (i : I) :
    secondIndicator p (tensorSimplePerm Z.obj.1 (ε) i).rep = -secondIndicator p i.rep := by
  let := fusionCategory_center ℂ C
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite L
  have sign (b : L) : S (J b) unit = - S b unit := by
    have swap (a : L) : S a unit = S unit a := congrArg (· / _) (sMatrix_swap (r) a unit)
    rw [swap, swap b]
    simp only [vacuum_entry, centerDimension_eq_pivotalDimension p (r)
      (centerBraidingTwist_induced p), Z.sign_dimension, neg_div]
  rw [← indicator p hs (r) (centerBraidingTwist_induced p),
    ← indicator p hs (r) (centerBraidingTwist_induced p), ← Equiv.sum_comp (J), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Z.sign_twist_square, Z.sign_coeff, sign, mul_neg, neg_mul]

end CatLib.FusionCenter.NegativeCentralInvolution
