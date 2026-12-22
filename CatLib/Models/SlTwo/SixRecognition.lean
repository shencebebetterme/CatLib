/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:33:10 +08:00
-/
module

public import CatLib.Models.SlTwo.SixGraph
public import CatLib.Models.SlTwo.Fields.Sine

/-! # Braided recognition of the level-six adjoint sector -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.Six
open CategoryTheory MonoidalCategory FusionCenter Transitive Fermionic Complex
open scoped Classical ComplexConjugate
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open WZW.OrthogonalDiagram BraidTower TensorLink
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "o" => fusionUnitClass (C:=C) ℂ
local notation "T" => twistScalar ℂ


def q : ℂ := exp (((Real.pi / 4 : ℝ) : ℂ) * I)

theorem qsq : q^2 = I := by
  rw [q,← exp_nat_mul]
  refine Eq.trans ?_ exp_pi_div_two_mul_I
  congr 1
  push_cast
  ring

theorem loop : (q - q⁻¹) * ((qdim 6 2 : ℂ) - 1) = 2*I := by
  have h : qdim 6 2 = 1 + 2 * Real.cos (Real.pi/4) := by
    refine (Field.second (k:=6) (by decide)).trans ?_
    norm_num
    rw [show 2*Real.pi / 8 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  rw [q,← exp_neg,exp_mul_I,← neg_mul,exp_mul_I,cos_neg,sin_neg,← ofReal_sin,h,
    Real.sin_pi_div_four,Real.cos_pi_div_four]
  push_cast
  have a := congrArg Complex.ofReal (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  push_cast at a
  linear_combination I*a

theorem separated : Function.Injective phase := by
  intro i j h
  have e := congrArg Complex.re h
  have f := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;> norm_num [phase] at *

namespace Sector
variable (G : Sector C)
local notation "X" => SimpleClass.rep (G.label 1)

theorem channels : VectorData.Channels (G.label 1) G.ribbon q (qdim 6 2) where
  returns := by rw [← G.unit,G.edge]; decide
  mult j i := by
    obtain ⟨j,rfl⟩ := G.label.surjective j
    obtain ⟨i,rfl⟩ := G.label.surjective i
    rw [G.rule]
    exact (by decide : ∀ j i : Fin 4, N j 1 i ≤ 1) _ _
  twist := G.twist 1
  dim := G.dim
  norm := norm_exp_ofReal_mul_I _
  nonreal := by rw [qsq]; intro h; have := congrArg Complex.re h; norm_num at this
  loop := loop
  nontrivial := by
    have h := qdim_pos 6 2
    intro e
    have p := congrArg Complex.re e
    norm_num at p
    linarith
  oriented := by
    refine ⟨G.label 2,G.label 1,?_,?_,?_,?_,?_,?_⟩
    · rw [← G.unit]; exact G.label.injective.ne (by decide)
    · rw [← G.unit]; exact G.label.injective.ne (by decide)
    · exact G.label.injective.ne (by decide)
    · rw [G.twist,mul_pow,I_sq,qsq,neg_one_mul]; rfl
    · rw [G.twist,mul_pow,neg_sq,I_sq,inv_pow,qsq,inv_I,neg_one_mul,neg_neg]; rfl
    intro i
    obtain ⟨i,rfl⟩ := G.label.surjective i
    rw [← G.unit,G.edge,G.label.injective.eq_iff,G.label.injective.eq_iff,G.label.injective.eq_iff]
    exact (by decide : ∀ i : Fin 4, 0 < N 1 1 i ↔ i = 0 ∨ i = 2 ∨ i = 1) _

theorem spans : G.channels.skein.Spans := by
  let : ExactPairing X X := exactPairingCongrRight G.channels.self_dual.some
  intro R cl up cross proj
  have sep : Function.Injective (twistScalar ℂ G.ribbon) := by
    intro i j
    obtain ⟨i,rfl⟩ := G.label.surjective i
    obtain ⟨j,rfl⟩ := G.label.surjective j
    rw [G.twist,G.twist,G.label.injective.eq_iff]
    exact @separated i j
  refine full sep G.channels.mult G.connected R cl up cross ?_
  intro m
  have v : fusionMultiplicity ℂ X X (o).rep = 1 :=
    le_antisymm (G.channels.mult _ _) (occurs_iff.mp G.channels.returns)
  have b : Module.finrank ℂ (𝟙_ C ⟶ X ⊗ X) = 1 :=
    (LinearEquiv.finrank_eq
      (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ (C:=C)) (Iso.refl (X ⊗ X)))).symm.trans v
  obtain ⟨z,hz⟩ := G.channels.skein.contract_eq b (tower X m)
  rw [hz]
  exact (cl _).smul z (proj m)

include G in
theorem recognition {B : Type*} [Category.{0} B] [BraidedFusionCategory ℂ B] (H : Sector B) :
    Nonempty (LinearBraidedEquivalence ℂ C B) := by
  obtain ⟨F,l,⟨b⟩⟩ := recognition_even G.spans H.spans
    ⟨1,fun d h => G.all _ (by omega)⟩ ⟨1,fun d h => H.all _ (by omega)⟩
  let : F.functor.Additive := Functor.additive_of_preserves_binary_products F.functor
  exact ⟨{ equiv := F, linear := l, braided := b }⟩

end Sector
end CatLib.SlTwo.SU2.Six
