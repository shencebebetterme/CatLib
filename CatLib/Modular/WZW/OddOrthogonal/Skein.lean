/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:22:06 +08:00
-/
module

public import CatLib.FusionCategory.IsotypicSpectrum
public import CatLib.Modular.WZW.OddOrthogonal.Signs

/-! # Braided reconstruction on the orthogonal graph -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "o" => fusionUnitClass (C:=C) ℂ
variable {n m : ℕ} {x i j k z : SimpleClass C} {a b c d : YoungDiagram}
variable {r : RibbonStructure C} {g : Graph n x} {w s : ℂ}
variable {q D : ℂ}
open Complex
open scoped ComplexConjugate
local notation "T" => twistScalar ℂ r
local notation "d" => ribbonSimpleDimension r
local notation "X" => SimpleClass.rep x
open Category MonoidalLinear Limits
namespace VectorData
namespace Channels
variable (V : Channels x r q D)

def parameters (q D : ℂ) : Parameters where
  dim := D
  twist := I
  linear := q - q⁻¹
  vacuum := (I⁻¹ - q) * (I⁻¹ + q⁻¹)

include V in
theorem active : (parameters q D).vacuum ≠ 0 := by
  apply mul_ne_zero
  · intro h
    have e := sub_eq_zero.mp h
    apply V.nonreal
    rw [← e,inv_pow,I_sq]
    norm_num
  intro h
  have e : q⁻¹ = -I⁻¹ := by linear_combination h
  apply V.nonreal
  apply inv_injective
  rw [← inv_pow,e,neg_sq,inv_pow,I_sq]

def part : Retract (o).rep (X ⊗ X) := V.returns.some

def vacuumIso : (o).rep ≅ 𝟙_ C := fusionUnitClassRepIso ℂ

def vacuum : Retract (𝟙_ C) (X ⊗ X) :=
  (Retract.ofIso (vacuumIso (C:=C)).symm).trans V.part

private theorem proj : projector V.vacuum = V.part.r ≫ V.part.i := by
  simp [projector,vacuum,Retract.ofIso]

include V in
private theorem rank_one : Module.finrank ℂ ((o).rep ⟶ X ⊗ X) = 1 :=
  le_antisymm (V.mult _ _) (occurs_iff.mp V.returns)

theorem eigen : I • (projector V.vacuum ≫ (β_ X X).hom) = projector V.vacuum := by
  rw [V.proj]
  simpa only [one_smul] using (Semisimple.retract_eigen_iff V.part _ I 1).mpr
    (V.spectrum.1 V.part.i)

theorem quad : (β_ X X).hom ≫ (β_ X X).hom =
    𝟙 (X ⊗ X) + (parameters q D).linear • (β_ X X).hom +
      (parameters q D).vacuum • projector V.vacuum := by
  have nz := I_ne_zero
  rw [V.proj]
  apply Semisimple.quadratic_of_retract_spectrum ℂ V.part V.rank_one nz
  intro j n
  by_cases e : j = (o)
  · subst j
    refine ⟨I⁻¹,by rw [mul_inv_cancel₀ nz]; exact V.spectrum.1,?_⟩
    rw [ite_eq_left rfl]
    dsimp only [parameters]
    have := V.q_ne
    field_simp
    ring
  rw [ite_eq_right e]
  rcases V.spectrum.2 j (occurs_iff.mpr n) e with h|h
  · exact ⟨q,h,by dsimp only [parameters]; have := V.q_ne; field_simp; ring⟩
  refine ⟨-q⁻¹,by rw [mul_neg,← neg_mul]; exact h,?_⟩
  dsimp only [parameters]
  have := V.q_ne
  field_simp
  ring

def skein : Skein (parameters q D) X where
  ribbon := r
  unit := V.vacuum
  dim := by rw [ribbonTrace_id_eq_ribbonSimpleDimension,V.dim]; rfl
  nonzero := V.d_ne
  twist := by
    rw [ribbonTrace_self_braiding]
    change T x * d x = I * D
    rw [V.twist,V.dim]
  square := by simpa only [Shape.constant,one_smul,Shape.cut] using V.quad
  eigen := V.eigen
  active := V.active

include V in
theorem self_dual : Nonempty (X ≅ Xᘁ) := by
  let := SimpleClass.fintype ℂ C
  have dual := fusionMultiplicity_unit ℂ x x
  have h : Nonempty (X ≅ Xᘁ) := by
    have v : fusionMultiplicity ℂ X X (o).rep = 1 := V.rank_one
    rw [v] at dual
    split at dual
    · rename_i eq
      let : Simple Xᘁ := simple_rightDual ℂ _
      apply SimpleClass.of_eq_iff.mp
      rw [SimpleClass.of_rep]
      exact eq
    norm_num at dual
  exact h

end Channels

variable (V : VectorData n x r q D w s)

abbrev skein := V.channels.skein

theorem spans : V.skein.Spans := by
  let := SimpleClass.fintype ℂ C
  let : ExactPairing X X := exactPairingCongrRight V.channels.self_dual.some
  exact V.phases.spans V.periodic V.skein

include V in
/-- Equal loop and skein parameters suffice, even with the opposite orientation
and the other parity labeling of the orthogonal vector graph. -/
theorem recognition {B : Type*} [Category.{0} B] [BraidedFusionCategory ℂ B]
    {r' : RibbonStructure B} {y : SimpleClass B} {w' s' : ℂ}
    (U : VectorData n y r' q D w' s') :
    ∃ F : C ≌ B, F.functor.Linear ℂ ∧ Nonempty F.functor.Braided :=
  recognition_even V.spans U.spans V.toGraph.covers U.toGraph.covers

end VectorData
end CatLib.WZW.OrthogonalDiagram
