/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:09:38 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalTwo.Symplectic
public import CatLib.Models.WZW.ExceptionalTwo.Adjoint
public import CatLib.FusionCategory.ModularHeight.IsingUniqueness

/-! # The Ising charge of the symplectic factor -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7.Two
open CategoryTheory DynkinType MonoidalCategory ClosedSimpleClasses FusionCenter Finset Real
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 1500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
local notation "U" => W E₇ 2
local notation "M" => quantumModel E₇ 2
local notation "R" => RibbonCategory.ribbon (C:=U)
local notation "Sub" => ClosedSimpleClasses ℂ U


def spin : ℂ := Complex.exp (π * Complex.I * 5 / 8)

theorem primitive : IsPrimitiveRoot spin 16 := by
  have p := (Complex.isPrimitiveRoot_exp 16 (by decide)).pow_of_coprime 5 (by decide)
  rw [← Complex.exp_nat_mul] at p
  unfold spin
  rw [show π * Complex.I * 5 / 8 = ((5:ℕ):ℂ) * (2 * π * Complex.I / ((16:ℕ):ℂ)) by
    push_cast; ring]
  exact p

theorem fermionic {X : Witt.Model ℂ} (r : RibbonStructure X.C) (p : PositiveRibbon r)
    (e : Fin 3 ≃ SimpleClass X.C) (d : ∀ i, fusionFPDim ℂ (e i).rep = ![1,1,√2] i)
    (t : ∀ i, twistScalar ℂ r (e i) = ![1,-1,spin] i) : Witt.FermionicFour X spin := by
  let := SimpleClass.fintype ℂ X.C
  have h : fusionGlobalFPDim (C:=X.C) ℂ = 4 := by
    rw [fusionGlobalFPDim_numbering ℂ e,Fin.sum_univ_three,d,d,d]
    norm_num
  refine Witt.fermionicFour_of_primitive p ?_ primitive h
  rw [multiplicativeCentralCharge_eq r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)]
  unfold PositiveRibbon at p
  simp only [p,Complex.norm_real,Real.norm_eq_abs,sq_abs,← Complex.ofReal_pow]
  rw [← Equiv.sum_comp e,← Equiv.sum_comp e (fun j => fusionFPDim ℂ j.rep ^ 2)]
  simp only [Fin.sum_univ_three,d,t]
  norm_num

abbrev model {t : DynkinType} {k : ℕ} (m : Model t k) : Witt.Model ℂ :=
  Witt.ofCategory ℂ m.C m.nondegenerate

theorem of_weights {t : DynkinType} {k : ℕ} (e : Fin 3 ≃ Weight t k)
    (d : ∀ i, (e i).qdim = ![1,1,√2] i) (a : ∀ i, (e i).twist = ![1,-1,spin] i) :
    Witt.FermionicFour (model (quantumModel t k)) spin := by
  let m := quantumModel t k
  exact fermionic (X:=model m) (RibbonCategory.ribbon (C:=W t k)) (quantumModel_positive t k)
    (e.trans m.labels) (fun i => (quantumModel_fpDim (e i)).trans (d i))
    (fun i => (m.twistScalar_eq (e i)).trans (a i))

abbrev symplectic := model (quantumModel (.C 2) 1)

theorem symplectic_spin : Witt.FermionicFour symplectic spin := by
  refine of_weights TypeC.Four.labels TypeC.Four.qdim ?_
  intro i
  rw [TypeC.Four.twist]
  fin_cases i
  · norm_num [TypeC.Four.expTable]
  · norm_num [TypeC.Four.expTable]
  · norm_num [TypeC.Four.expTable,spin]

def small (i : Fin 3) := i.castLE (by decide : 3 ≤ 6)

theorem spin_phases (i : Fin 3) : twistScalar ℂ (R) (index (small i)) = ![1,-1,spin] i := by
  rw [phase]
  fin_cases i <;> dsimp only
  · erw [show expTable (small 0) = 0 by rfl]; norm_num
  · erw [show expTable (small 1) = 120 by rfl]
    change _ = -1
    rw [show π * Complex.I * ((120:ℤ):ℂ) / 40 = 2 * π * Complex.I + π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I,Complex.exp_pi_mul_I,one_mul]
  · erw [show expTable (small 2) = 105 by rfl]
    change _ = spin
    rw [show π * Complex.I * ((105:ℤ):ℂ) / 40 = 2 * π * Complex.I + π * Complex.I * 5 / 8 by
      push_cast; ring,Complex.exp_add,Complex.exp_two_pi_mul_I,one_mul]
    rfl

end CatLib.WZW.TypeE7.Two
