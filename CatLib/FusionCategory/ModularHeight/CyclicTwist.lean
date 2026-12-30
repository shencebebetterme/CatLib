/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:03:34 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicCount
public import CatLib.FusionCategory.LocalModuleRibbon
public import CatLib.TensorCategory.Condensation.FreeBraiding
public import CatLib.FusionCategory.Pointed.PreMetricIdentification
public import CatLib.Models.Ising.Symbols

/-! # The quadratic scalar and the self-braiding descend to the four local lines -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open CategoryTheory MonoidalCategory AbelianThreeCocycle FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000

variable (N : ℕ) [NeZero N]
local notation "v" => cocycle N
local notation "Rg" => Mon.X (regular N)
local notation "D" => LocalModules Rg
attribute [local instance] braidedFusion commutative Abelian.hasFiniteBiproducts localFusion

theorem twist_generator : ((form N).q (label N 1) : ℂ) = (Ising.ζ ^ 2)⁻¹ := by
  have hN := NeZero.pos N
  rw [quadratic, label, mul_one, rep_degree, Nat.mod_eq_of_lt (by unfold modulus; nlinarith),
    root, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    inv_pow, Ising.ζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 2
  unfold modulus
  push_cast
  have h : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [h]
  ring

theorem twist_label (i : ℕ) :
    ((form N).q (label N i) : ℂ) = ((Ising.ζ ^ 2)⁻¹) ^ (i*i) := by
  have h : (form N).q (label N 1 ^ i) = (form N).q (label N 1) ^ (i*i) :=
    quadratic_pow (diagonal _ _ (v)) (label N 1) i
  rw [label_pow, one_mul] at h
  rw [h, Units.val_pow_eq_pow_val, twist_generator]

theorem twist_branch (i : ℕ) :
    (LocalModules.ribbon ℂ Rg (connected N) (ribbon N)
      ((positive N).twist_eq_id (connected N))).θ.hom.app (branch N i) =
      ((Ising.ζ ^ 2)⁻¹ ^ (i*i)) • 𝟙 (branch N i) := by
  apply (LocalModules.forget Rg).map_injective
  rw [Functor.map_smul, ← twist_label N i]
  let X := RibbonModel.line (v) (label N i)
  change (RibbonModel.ribbon (v)).θ.hom.app (X ⊗ Rg) =
    ((form N).q (label N i) : ℂ) • 𝟙 _
  rw [(RibbonModel.ribbon (v)).tensor, (positive N).twist_eq_id (connected N),
    show (doubleBraiding X Rg).hom = 𝟙 _ from central N i, Category.id_comp,
    tensorHom_id, RibbonModel.twist_line, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  rfl

theorem self_branch (i : ℕ) :
    (β_ (branch N i) (branch N i)).hom =
      ((form N).q (label N i) : ℂ) • 𝟙 _ := by
  let X := RibbonModel.line (v) (label N i)
  let T := rightModuleMonad Rg
  have h := RightModules.freeCotensorator_crossing Rg X X (branch N i).property
  have eq : (β_ X X).hom = ((form N).q (label N i) : ℂ) • 𝟙 _ := self_line (v) _
  apply ObjectProperty.hom_ext
  apply (cancel_epi (Functor.OplaxMonoidal.δ T.free X X)).mp
  change _ ≫ RightModules.localCrossing _ _ (branch N i).property =
    _ ≫ (((form N).q (label N i) : ℂ) • 𝟙 _)
  erw [h, eq, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp]

abbrev pointedFusion : PointedFusionCategory ℂ D :=
  PointedFusionCategory.ofExisting ℂ D (pointed_local N)

attribute [local instance] pointedFusion

theorem local_form (i : ℕ) :
    letI := PointedBraiding.finiteUnits ℂ D
    (PointedBraiding.fusionForm ℂ D).q (generator N ^ i) = (form N).q (label N i) := by
  let := (localFusion N).rigid
  let := PointedBraiding.finiteUnits ℂ D
  let := FusionCategory.simpleUnit (C := D) ℂ
  let e : branch N i ≅ PointedBraiding.rep (generator N ^ i) :=
    (fromSkeletonToSkeletonIso _).symm ≪≫ (fromSkeleton D).mapIso (eqToIso (generator_pow N i).symm)
  let h := branch_invertible N i
  let := (h.tensor h).simple
  exact Units.ext (smul_left_injective ℂ (id_nonzero _)
    ((PointedBraiding.self_spec_of_iso (hasScalarEnd_unit ℂ (C := D)) e).symm.trans
      (self_branch N i)))

end CatLib.CyclicMetric
