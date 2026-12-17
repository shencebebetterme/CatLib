/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:29:56 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GeneralizedRotationPeriod
public import Mathlib.LinearAlgebra.Trace

/-! # Generalized indicators of positive degree

The trace of an integer power of the rotation defines the generalized
indicator on a central simple. Increasing the winding by one full turn
multiplies the trace by the inverse twist.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
namespace CatLib
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (i : SimpleClass (Center C)) (V : C)

/-- Rotation with an arbitrary central input is invertible. A full turn
precomposes by an isomorphism, also for nonsimple inputs. -/
def centralRotationUnit (Z : Center C) (m : ℕ) :
    (Module.End ℂ (Z.1 ⟶ tensorPowerObject V (m+1)))ˣ :=
  let R := generalizedRotationLinear ℂ Z p V m
  let P := Linear.leftComp ℂ (tensorPowerObject V (m+1)) (r.θ.hom.app Z).f
  have pow (f : Z.1 ⟶ tensorPowerObject V (m+1)) : (R^(m+1)) f = (r.θ.inv.app Z).f ≫ f :=
    generalizedRotationLinear_pow_apply ℂ Z p r.toBraidingTwist ht V m f
  have hu : IsUnit (R^(m+1)) := by
    refine ⟨⟨R^(m+1),P,?_,?_⟩,rfl⟩
    · ext f
      change (R^(m+1)) (P f)=f
      rw [pow]
      change (r.θ.inv.app Z).f ≫ (r.θ.hom.app Z).f ≫ f=f
      rw [←Category.assoc,←Center.comp_f,Iso.inv_hom_id_app]; simp
    · ext f
      change (r.θ.hom.app Z).f ≫ (R^(m+1)) f=f
      rw [pow,←Category.assoc,←Center.comp_f,Iso.hom_inv_id_app]; simp
  ((isUnit_pow_iff (Nat.succ_ne_zero m)).mp hu).unit

omit [IsFusionCategory ℂ (Center C)] in
theorem centralRotationUnit_val (Z : Center C) (m : ℕ) :
    (centralRotationUnit p r ht V Z m).val = generalizedRotationLinear ℂ Z p V m :=
  IsUnit.unit_spec _

/-- Rotation on a central simple. -/
def generalizedRotationUnit (m : ℕ) : (Module.End ℂ (i.rep.1 ⟶ tensorPowerObject V (m+1)))ˣ :=
  centralRotationUnit p r ht V i.rep m

omit [IsFusionCategory ℂ (Center C)] in
theorem generalizedRotationUnit_val (m : ℕ) :
    (generalizedRotationUnit p r ht i V m).val = generalizedRotationLinear ℂ i.rep p V m :=
  IsUnit.unit_spec _

/-- The indicator of degree m+1 and integer winding l on the central simple i. -/
def generalizedIndicator (m : ℕ) (l : ℤ) : ℂ :=
  LinearMap.trace ℂ _ ((generalizedRotationUnit p r ht i V m ^ l).val)

/-- The T-generator of the torus action adds one full turn. -/
theorem generalizedIndicator_add_degree (m : ℕ) (l : ℤ) :
    generalizedIndicator p r ht i V m ((m+1:ℕ)+l) =
      (twistScalar ℂ r i)⁻¹ * generalizedIndicator p r ht i V m l := by
  simp only [generalizedIndicator,zpow_add,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val,
    generalizedRotationUnit_val,generalizedRotationLinear_pow_simple p r ht i V m,
    smul_mul_assoc,one_mul,map_smul,smul_eq_mul]

/-- In degree one the indicator is the central multiplicity times the indicated twist power. -/
theorem generalizedIndicator_degree_one (l : ℕ) :
    generalizedIndicator p r ht i V 0 l =
      (Module.finrank ℂ (i.rep.1 ⟶ V) : ℂ) * (twistScalar ℂ r i)⁻¹ ^ l := by
  have R := generalizedRotationLinear_pow_simple p r ht i V 0
  change generalizedRotationLinear ℂ i.rep p V 0 ^ 1 = _ at R
  rw [pow_one] at R
  have dim : Module.finrank ℂ (i.rep.1 ⟶ tensorPowerObject V (0+1)) = Module.finrank ℂ (i.rep.1 ⟶ V) :=
    (Linear.homCongr ℂ (Iso.refl i.rep.1) (ρ_ V)).finrank_eq
  simp only [generalizedIndicator,zpow_natCast,Units.val_pow_eq_pow_val,generalizedRotationUnit_val,R,
    smul_pow,one_pow,map_smul,smul_eq_mul,LinearMap.trace_one,dim,mul_comm]

end CatLib
