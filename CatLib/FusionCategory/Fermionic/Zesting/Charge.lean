/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:49:03 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.ModularData
public import CatLib.FusionCategory.Fermionic.Translation

/-! # Zesting multiplies the central charge by a primitive eighth root -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ} (i : LinearBraidedEmbedding ℂ B.C X.C)
variable (h : SuperWitt.IsMinimalExtension B X i)
local notation "H" => isFermion i
local notation "F" => includePiece (H) X.nd
local notation "L" => labels (H) X.nd
variable {r : RibbonStructure X.C} {s : RibbonStructure (model i).C}
variable (pr : PositiveRibbon r) (ps : PositiveRibbon s)

def translatePerm := tensorSimplePerm (fermion i) (H).square.some
local notation "P" => translatePerm i
local notation "A" => label (H)

include pr in
theorem translate (j : SimpleClass X.C) :
    twistScalar ℂ r ((P) j) = -((sign ((A) j).odd : ℂˣ) : ℂ) * twistScalar ℂ r j := by
  apply smul_left_injective ℂ (id_nonzero ((P) j).rep)
  dsimp only
  rw [twistScalar_smul_id]
  apply ModularHeight.twist_iso (tensorSimplePermRep (fermion i) (H).square.some j)
  have m : (doubleBraiding (fermion i) j.rep).hom =
      ((sign ((A) j).odd : ℂˣ) : ℂ) • 𝟙 _ := ((A) j).degree
  rw [r.tensor,m,ModularHeight.fermion_twist pr (H),← twistScalar_smul_id ℂ r j]
  simp only [MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,smul_smul]
  simp [mul_comm]

variable [Fintype (SimpleClass X.C)] [Fintype (SimpleClass (model i).C)]
include h pr ps

theorem gauss : ribbonGaussSum s = (phase : ℂ) * ribbonGaussSum r := by
  let w (j : SimpleClass X.C) := twistScalar ℂ r j * ribbonSimpleDimension r j ^ 2
  have m : (∑ j, w j) - ∑ j, w ((P) j) = 0 := by rw [Equiv.sum_comp,sub_self]
  apply sub_eq_zero.mp
  rw [show (0 : ℂ) = (1 - (phase : ℂ)) / 2 * ((∑ j, w j) - ∑ j, w ((P) j)) by rw [m,mul_zero]]
  unfold ribbonGaussSum
  rw [← Equiv.sum_comp (L),Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [w]
  rw [t_matrix i h pr ps,translate i pr,ps,pr,pr,fp i h,translatePerm,
    fusionFPDim_iso ℂ (tensorSimplePermRep (fermion i) (H).square.some j),
    fusionFPDim_tensor,fpLine,one_mul]
  cases ((A) j).odd <;> simp [factor,sign] <;> ring

theorem charge : multiplicativeCentralCharge s = (phase : ℂ) * multiplicativeCentralCharge r := by
  have n : ‖(phase : ℂ)‖ = 1 := by simp [phase,Complex.norm_exp]
  rw [multiplicativeCentralCharge,multiplicativeCentralCharge,gauss i h pr ps,norm_mul,n,
    one_mul,mul_div_assoc]

theorem distinct : Witt.classOf (model i) ≠ Witt.classOf X := by
  intro e
  have u := Witt.charge_eq_of_class_eq e ps pr
  rw [charge i h pr ps] at u
  have nz : multiplicativeCentralCharge r ≠ 0 := by
    have a := multiplicativeCentralCharge_norm r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)
    exact norm_ne_zero_iff.mp (a.symm ▸ one_ne_zero)
  have eq := mul_right_cancel₀ nz (u.trans (one_mul _).symm)
  have p := phase_sq
  rw [eq,one_mul] at p
  simpa using congrArg Complex.re p

end CatLib.Fermionic.Zest