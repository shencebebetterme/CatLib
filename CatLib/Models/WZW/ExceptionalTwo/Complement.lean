/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:10:33 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalTwo.Spin
public import CatLib.FusionCategory.MugerBraidedDecomposition

/-! # Identification of the centralizer in E₇ at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7.Two
open CategoryTheory DynkinType MonoidalCategory ClosedSimpleClasses FusionCenter Finset Real
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
local notation "U" => W E₇ 2
local notation "M" => quantumModel E₇ 2
local notation "R" => RibbonCategory.ribbon (C:=U)
local notation "Sub" => ClosedSimpleClasses ℂ U
attribute [local instance] numbered

theorem low (i : Fin 6) (h : dims i ^ 2 ≤ 2) : i.val < 3 := by
  have a : 2 < φ^2 := by rw [Real.goldenRatio_sq]; linarith [Real.one_lt_goldenRatio]
  have b : 2 < (√2 * φ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith
  fin_cases i
  · decide
  · decide
  · decide
  · exact (a.not_ge h).elim
  · exact (a.not_ge h).elim
  · exact (b.not_ge h).elim

theorem small_labels (T : Sub) (size : T.fpDim = 4)
    (rank : Nat.card (SimpleClass T.Category) = 3) :
    ∃ e : Fin 3 ≃ SimpleClass T.Category, ∀ i, (T.simpleEquiv (e i)).val = index (small i) := by
  let := SimpleClass.fintype ℂ T.Category
  let f (x : SimpleClass T.Category) := index.symm (T.simpleEquiv x).val
  have h (x : SimpleClass T.Category) : (f x).val < 3 := by
    apply low
    rw [← fp,show index (f x) = _ from index.apply_symm_apply _,← sub_fp]
    have u := single_le_sum (f:=fun y : SimpleClass T.Category => fusionFPDim ℂ y.rep ^ 2 - 1)
      (fun i _ => sub_nonneg.mpr (one_le_fusionFPDim_sq ℂ i)) (mem_univ x)
    rw [sum_sub_distrib,sum_const,card_univ,← Nat.card_eq_fintype_card,rank] at u
    have a : (∑ i : SimpleClass T.Category, fusionFPDim ℂ i.rep ^ 2) = 4 :=
      (fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass T.Category))).symm.trans size
    rw [a] at u
    norm_num at u
    linarith
  let g (x : SimpleClass T.Category) : Fin 3 := ⟨(f x).val,h x⟩
  have inj : Function.Injective g := by
    intro x y e
    apply T.simpleEquiv.injective
    apply Subtype.ext
    apply index.symm.injective
    exact Fin.ext (congrArg (Fin.val (n:=3)) e)
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by rw [← Nat.card_eq_fintype_card,rank,Fintype.card_fin]⟩)
  refine ⟨e.symm,fun i => ?_⟩
  apply index.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Fin.ext (congrArg (Fin.val (n:=3)) (e.apply_symm_apply i))

theorem ising (T : Sub) (nd : IsMugerNondegenerate T.Category) (size : T.fpDim = 4)
    (rank : Nat.card (SimpleClass T.Category) = 3) :
    Nonempty (LinearBraidedEquivalence ℂ T.Category symplectic.C) := by
  obtain ⟨e,h⟩ := small_labels T size rank
  have a : Witt.FermionicFour (Witt.ofCategory ℂ T.Category nd) spin := by
    refine fermionic (T.restrictRibbon (R)) ?_ e ?_ ?_
    · intro i
      rw [Transitive.factor_dim,quantumModel_positive,sub_fp]
    · intro i
      rw [sub_fp,h,fp]
      fin_cases i <;> rfl
    intro i
    rw [← Transitive.factor_twist,h,spin_phases]
  have b := symplectic_spin
  have n := primitive.ne_one (by decide)
  exact Witt.anisotropic_unique (a.class_eq b) (a.anisotropic n) (b.anisotropic n)

theorem total : fusionGlobalFPDim (C:=U) ℂ = (5+√5)/2 * 4 := by
  rw [fusionGlobalFPDim_numbering ℂ index]
  simp only [fp]
  norm_num [Fin.sum_univ_succ,dims,mul_pow,Real.goldenRatio_sq]
  rw [Real.goldenRatio]
  ring

end CatLib.WZW.TypeE7.Two
