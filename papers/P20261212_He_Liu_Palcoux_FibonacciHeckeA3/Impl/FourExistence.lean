/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.RegularModule
public import CatLib.FusionCategory.Finiteness.MoritaPreimage
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Table
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FourBound
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FourActions

/-! # Transporting the algebra of Proposition 8.1

The overlap first gives a choice of ranks four and eight. The image
of the regular module has squared normalized dimension `4 + 6φ`.
Its two columns exclude rank eight.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open SemisimpleModuleModel Actions DualModuleCategory Frobenius.Local HeckeRules
open scoped goldenRatio Classical
attribute [local instance] mixedFusion mixedAbelian mixedLinear mixedFinite
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    {H : HeckeRules C} {M N : SemisimpleModuleModel.{u} ℂ C}

local instance mixedRigid (P : SemisimpleModuleModel.{u} ℂ C) :
    RigidCategory (DualModuleCategory C P.carrier ℂ)ᴹᵒᵖ := (mixedFusion P).rigid

theorem HeckeRules.Lifts.natCard {r : Model} (hm : H.Lifts M r) :
    Nat.card (SimpleClass M.carrier) = r.rank := by
  let := finite_model M
  let := SimpleClass.fintype ℂ M.carrier
  exact Nat.card_eq_fintype_card.trans hm.card

namespace HeckeCenter
variable (H : HeckeRules C) (h : HeckeCenter C)
local notation "K" => RightExactModuleFunctor C M.carrier N.carrier ℂ
local notation "D" => (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ

include h in
theorem four_of_six (hm : H.Lifts M .r2) (six : Nat.card (SimpleClass K) = 6)
    (B : Mon D) (dim : fusionFPDim ℂ B.X = 4 + 6*φ)
    (T : ModuleEquivalence D (RightModules B.X) K) : H.Lifts N .r4 := by
  have two : (h.partner M).m = candidate 2 1 :=
    (h.partner M).fixed.heckeRank_two_iff.mp ((h.heckeRank_partner H M).trans hm.natCard)
  rw [h.mixed, two] at six
  rcases (h.partner N).fixed.exceptionalRank_six_iff.mp six with eight | four
  · obtain ⟨ss,nz,irr⟩ := mixedSemisimple M N
    let := SimpleClass.fintype ℂ K
    let := (mixedFusion M).rigid
    obtain ⟨d,hd,norm,scale⟩ := mixed_scale M N
    have sq := (regular_square hd irr ss norm B T).trans dim
    have le := H.target_rank_le_six hm _ _ (scale _) sq
    rw [← h.heckeRank_partner H N, eight, show heckeRank (candidate 2 0) = 8 from
      (rank_table 3).1] at le
    omega
  · have card : Nat.card (SimpleClass N.carrier) = 4 := by
      rw [← h.heckeRank_partner H N, four]
      exact (rank_table 1).1
    apply (H.actionRow_iff N _).mp
    have eq := (H.actionRow_rank (moduleClass N)).trans card
    revert eq
    cases H.actionRow (moduleClass N) <;> decide

end HeckeCenter

section Small
variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (h : HeckeCenter C) {M : SemisimpleModuleModel.{0} ℂ C}
local notation "D" => (DualModuleCategory C M.carrier ℂ)ᴹᵒᵖ

include h in
/-- Proposition 8.2, including the action row of the transported module. -/
theorem HeckeCenter.proposition8_2 (hm : H.Lifts M .r2)
    {e : Fin 7 ≃ SimpleClass D} (R : MixedTwo.Rules e)
    (cells : AlgebraX5.Presentation (e 5).rep)
    (fusion : ∀ i j, fusionMultiplicity ℂ (e i).rep (e 5).rep (e j).rep = RankSix.rightX5 i j) :
    ∃ N : SemisimpleModuleModel.{0} ℂ C, H.Lifts N .r4 := by
  obtain ⟨B,obj,conn,sep,six⟩ := AlgebraX5.Presentation.rank_six e R.unitIso cells fusion
  have dim : fusionFPDim ℂ B.X = 4 + 6*φ := by
    let := SimpleClass.fintype ℂ D
    rw [fusionFPDim_sum_simples, ← e.sum_comp]
    have d (i : Fin 7) : fusionFPDim ℂ (e i).rep = Row.r2.dim i := R.dim i
    simp only [obj, d, RankSix.support, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num [Row.dim, Row.a, Row.b]
    ring
  let := finite_model M
  let := RightModules.finiteAbelian ℂ B
  let irr := RightModules.indecomposable_of_separable_of_finrank_one ℂ B.X sep conn
  let : Nonempty (SimpleClass (RightModules B.X)) := Nat.card_pos_iff.mp (by omega : 0 <
    Nat.card (SimpleClass (RightModules B.X))) |>.1
  let := bimoduleFusion ℂ B sep irr
  let t := bimoduleMoritaDual ℂ B sep irr
  obtain ⟨N,⟨T⟩,_⟩ := SemisimpleModuleModel.moritaPreimage (C := C) (k := ℂ) M.semisimple M.nonzero
    (R := RightModules B.X) (L := Bimod B B) (RightModules.linearModuleCategory ℂ B.X)
      (RightModules.exactAction_of_separable ℂ B.X sep) t
  have count := (Nat.card_congr
    (SimpleClass.equivOfEquivalence T.toFunctor.asEquivalence.symm)).trans six
  exact ⟨N, h.four_of_six H hm count B dim T⟩

end Small
end CatLib.MoritaClassification
