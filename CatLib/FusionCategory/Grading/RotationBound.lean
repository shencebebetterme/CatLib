/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:30:02 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorOrder
public import CatLib.FusionCategory.Indicators.Exponent

/-! # Bounding tensor order by the Frobenius–Schur exponent -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false

/-- A dimension-valued indicator forces a return of the unit.
This works in any characteristic and does not require sphericity. -/
theorem simpleTensorOrder_le_of_rotation (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] (p : PivotalStructure C)
    (X : C) [Simple X] (n : ℕ)
    (h : LinearMap.trace k _ (cyclicRotationLinear k p X n) = pivotalDimension k p X) :
    simpleTensorOrder k X ≤ n+1 := by
  apply (simpleTensorOrder_spec k X).2
  refine ⟨Nat.succ_pos _,?_⟩
  by_contra! z
  have e : cyclicRotationLinear k p X n = 0 := LinearMap.ext fun f => z _
  rw [e,map_zero] at h
  exact simple_quantumDimension_ne_zero k (X := X) (p.iso.app X) h.symm

/-- Least positive degree with dimension-valued indicators for every object.
The infimum is infinite if there is no simultaneous period. -/
def rotationExponent (k : Type*) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C) : ENat :=
  ⨅ n : {n : ℕ // ∀ V : C, LinearMap.trace k _ (cyclicRotationLinear k p V n) =
    pivotalDimension k p V}, ((n.val + 1 : ℕ) : ENat)

theorem simpleTensorOrder_le_rotationExponent (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] (p : PivotalStructure C) (X : C) [Simple X] :
    (simpleTensorOrder k X : ENat) ≤ rotationExponent k p :=
  le_iInf fun n => ENat.natCast_le_natCast.mpr
    (simpleTensorOrder_le_of_rotation k p X n.val (n.property X))

theorem rotationExponent_eq {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    rotationExponent ℂ p = frobeniusSchurExponent p hs := by
  apply le_antisymm
  · have pos : 0 < frobeniusSchurExponent p hs := ribbonTwistLevel_pos _
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    refine iInf_le_of_le ⟨n,(frobeniusSchurExponent_dvd_iff p hs n).mp (dvd_of_eq hn)⟩ ?_
    exact ENat.natCast_le_natCast.mpr hn.ge
  exact le_iInf fun n => ENat.natCast_le_natCast.mpr (Nat.le_of_dvd (Nat.succ_pos _)
    ((frobeniusSchurExponent_dvd_iff p hs n.val).mpr n.property))

/-- The rotation definition of the exponent also gives the exact matrix
order, with no choice of a simple basis for the Drinfeld center in the statement. -/
theorem rotationExponent_eq_orderOf_twists {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] [Fintype (SimpleClass C)] (s : RibbonStructure C) (hm : s.IsModular ℂ) :
    rotationExponent ℂ s.toBraidingTwist.toPivotal =
      (orderOf (Matrix.diagonal (twistScalar ℂ s)) : ENat) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  rw [rotationExponent_eq _ s.isSpherical, frobeniusSchurExponent_eq_orderOf_twists s hm]

/-- Natale, Remark 3.2, using the order of the twist on the spherical center. -/
theorem simpleTensorOrder_le_exponent {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (X : C) [Simple X] :
    simpleTensorOrder ℂ X ≤ frobeniusSchurExponent p hs := by
  apply ENat.natCast_le_natCast.mp
  rw [← rotationExponent_eq]
  exact simpleTensorOrder_le_rotationExponent ℂ p X

end CatLib
