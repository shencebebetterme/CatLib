/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:03:47 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurRepresentation
public import CatLib.TensorCategory.Condensation.SchurSpecial
public import CatLib.TensorCategory.Condensation.Subfactorizable
public import CatLib.FusionRing.Analysis.DiagonalAdjoint

/-! # Positive diagonal for every subfactorizable fusion bialgebra

Liu–Palcoux–Wu, Propositions 3.3 and 5.18. The tensor action of
the Fourier algebra compresses along a cup to the action of the dual
convolution. Positivity on the whole algebraic tensor product yields
the dual Young inequality with constant one.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open UnitaryMonoidalCategory MonoidalPreadditive MonoidalLinear Limits
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
variable {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [CStarCategory C] [UnitaryMonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C} [MonObj A]
    {I B : Type*} [Fintype I] [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    {E : Coordinates I A} {s : ScalarUnit C} {frob : IsBimoduleComultiplication (dagger μ[A])}
    {P : FusionBialgebra I B} (M : Model E s frob P)

open scoped TensorProduct
namespace Model

theorem compress (v : B ⊗[ℂ] B) :
    cut A ≫ M.tensorAction v ≫ dagger (cut A) =
      P.integral 1 • M.action (P.tensorProductMap v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    rw [M.tensorAction_tmul,P.tensorProductMap_tmul]
    change _ = P.integral 1 • coact (M.operator _)
    rw [M.operator_dual]
    exact cut_compression frob M.special _ _
  | add v w h k =>
    rw [map_add,Preadditive.add_comp,Preadditive.comp_add,h,k,map_add,map_add,smul_add]

theorem compression_square (a : B) (v : B ⊗[ℂ] B) :
    let z := vacuum A ≫ dagger (M.action a) ≫ cut A ≫ dagger (M.tensorAction v)
    scalar s (z ≫ dagger z) =
      P.integral 1 * P.trace (a * P.tensorProductMap (v * star v) * star a) := by
  dsimp only
  rw [M.action_trace,M.action_mul,M.action_mul,M.action_star,← smul_eq_mul,← map_smul,
    ← Linear.comp_smul,← Linear.smul_comp,← Linear.comp_smul,← Linear.smul_comp,
    ← M.compress,M.tensorAction_mul,M.tensorAction_star]
  simp only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger,assoc]

include M in
theorem positiveDiagonal : P.PositiveDiagonal := by
  apply P.positiveDiagonal_of_compression
  intro a v
  rw [← inv_mul_cancel_left₀ M.constant_pos.ne' (P.trace _)]
  apply mul_nonneg (inv_nonneg.mpr M.constant_pos.le)
  rw [← M.compression_square]
  let z := vacuum A ≫ dagger (M.action a) ≫ cut A ≫ dagger (M.tensorAction v)
  change 0 ≤ scalar s (z ≫ dagger z)
  by_cases h : z = 0
  · rw [h,zero_comp,map_zero]
  exact (scalar_square s h).le

end Model

end CatLib.QuantumSchur

namespace CatLib.FusionBialgebra.Subfactorizable
open CategoryTheory QuantumSchur
variable {I B : Type*} [Fintype I] [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
  {P : FusionBialgebra I B} (h : P.Subfactorizable)
include h

theorem multiplicative : P.weights.Multiplicative := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨M⟩⟩ := h
  exact M.multiplicative

theorem positiveDiagonal : P.PositiveDiagonal := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨M⟩⟩ := h
  exact M.positiveDiagonal

/-- Proposition 3.3, without a categorification assumption on the based ring. -/
theorem dualSchur : P.DualSchur := P.dualSchur_of_diagonal h.positiveDiagonal

/-- Proposition 5.18 on the function side. -/
theorem young : P.Young 1 := P.young_of_multiplicative h.multiplicative

/-- Proposition 5.18 on the possibly noncommutative Fourier side. -/
theorem dualYoung [FiniteDimensional ℂ B] : P.DualYoung :=
  P.dualYoung_of_positiveDiagonal h.positiveDiagonal

end CatLib.FusionBialgebra.Subfactorizable
