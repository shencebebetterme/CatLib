/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:22:06 +08:00
-/
module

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

def vacuum : Retract (𝟙_ C) (X ⊗ X) where
  i := (vacuumIso (C:=C)).inv ≫ V.part.i
  r := V.part.r ≫ (vacuumIso (C:=C)).hom
  retract := by simp [V.part.retract_assoc]

private theorem proj : projector V.vacuum = V.part.r ≫ V.part.i := by
  simp [projector,vacuum]

include V in
private theorem rank_one : Module.finrank ℂ ((o).rep ⟶ X ⊗ X) = 1 :=
  le_antisymm (V.mult _ _) (occurs_iff.mp V.returns)

private theorem through {j : L} (f : j.rep ⟶ X ⊗ X) :
    f ≫ projector V.vacuum = if j = (o) then f else 0 := by
  rw [V.proj]
  split_ifs with e
  · subst j
    have ne : V.part.i ≠ 0 := fun h => id_nonzero _ (by rw [← V.part.retract,h,zero_comp])
    obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ ne).mp V.rank_one f
    rw [Linear.smul_comp,V.part.retract_assoc]
  have zero : f ≫ V.part.r = 0 := by
    by_contra n
    have := isIso_of_hom_simple n
    apply e
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso (f ≫ V.part.r)⟩
  rw [← assoc,zero,zero_comp]

theorem eigen : I • (projector V.vacuum ≫ (β_ X X).hom) = projector V.vacuum := by
  have h := V.spectrum.1 V.part.i
  rw [Linear.comp_smul,one_smul] at h
  rw [V.proj,assoc,← Linear.comp_smul,h]

theorem quad : (β_ X X).hom ≫ (β_ X X).hom =
    𝟙 (X ⊗ X) + (parameters q D).linear • (β_ X X).hom +
      (parameters q D).vacuum • projector V.vacuum := by
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple (k:=ℂ) _)
  intro j f
  change f ≫ _ = f ≫ _
  by_cases n : f = 0
  · rw [n,zero_comp,zero_comp]
  have nz := I_ne_zero
  suffices ∃ v : ℂ, OnLine x j (I * v) ∧
      v^2 = 1 + (parameters q D).linear * v + (if j = (o) then (parameters q D).vacuum else 0) by
    obtain ⟨v,l,hv⟩ := this
    have ev : f ≫ (β_ X X).hom = v • f := by
      have h := l f
      rw [Linear.comp_smul,mul_smul] at h
      exact smul_right_injective _ nz h
    rw [Preadditive.comp_add,Preadditive.comp_add,comp_id,Linear.comp_smul,Linear.comp_smul,
      V.through,← assoc,ev,Linear.smul_comp,ev,smul_smul,smul_smul,← pow_two,hv,add_smul,
      add_smul,one_smul]
    split <;> simp

  by_cases e : j = (o)
  · subst j
    refine ⟨I⁻¹,by rw [mul_inv_cancel₀ nz]; exact V.spectrum.1,?_⟩
    rw [ite_eq_left rfl]
    dsimp only [parameters]
    have := V.q_ne
    field_simp
    ring
  rw [ite_eq_right e]
  rcases V.spectrum.2 j (occurs_of_in n) e with h|h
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
