/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:52:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityDimension
public import CatLib.FusionCategory.Frobenius.LocalTheorem

/-! # Local divisibility by the restricted exchange product

Form the parity corner directly on E, EJ, J*E and J*EJ. This avoids
comparison of the original traces with traces in a new linking category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter BlockMorita Exchange LocalBlock LocalTrace
open scoped Classical CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion ClosedSimpleClasses.fusionCategory Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable (global : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T], Divisibility T)

section Rectangular

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    [Fintype (SimpleClass (Block u u))] (E : ClosedSimpleClasses ℂ (Block u u))
    {J : A} [Simple J]

omit [Simple V] in
theorem Exchange.of_block (hj : block u v J) (h : E.property (blockEnd hj)) :
    OrbitData u v J (underlying E) where
  hj := hj
  he := fun _ a => a.choose
  one := ⟨(𝟙_ (Block u u)).property,E.property.prop_unit⟩
  mem := underlying_end E hj h
  dual {X} a := by
    obtain ⟨hx,hX⟩ := a
    let K : Block u u := ⟨X,hx⟩
    let e := rightDualIso (HasRightDual.exact (X := K))
      (diagonalPairing (X := K) (Y := opposite K) (HasRightDual.exact (X := X)))
    exact ⟨(opposite K).property,E.isTensor.of_iso e (E.isTensor.dual hX).2⟩

include global in
theorem LocalTrace.block_of_global (hj : block u v J) (h : E.property (blockEnd hj))
    (s : J ≅ (doubleDual A).obj J) :
    IsIntegral ℤ (E.categoricalDim ^ 2 / blockNormOfIso ℂ u v s) := by
  rw [← restricted_diagonal u E]
  exact (Exchange.of_block E hj h).divides global s

end Rectangular

section Regular
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
local instance : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ

theorem Exchange.regular_norm {X : C} (s : X ≅ (doubleDual C).obj X) :
    blockNormOfIso ℂ (Retract.refl (𝟙_ C)) (Retract.refl (𝟙_ C)) s = squaredNormOfIso ℂ s := by
  have sc {Y Z : C} (a : ExactPairing Y Z) (b : ExactPairing Z Y) :
      unitComponent ℂ (Retract.refl (𝟙_ C)) (End.of (a.coevaluation' ≫ b.evaluation')) =
        pairingTrace ℂ a b := by
    apply smul_left_injective ℂ (id_nonzero (𝟙_ C))
    dsimp only
    rw [unitComponent_spec,← pairingTrace_asHom]
    simp
  rw [blockNormOfIso,blockPairingNorm,sc,sc,← pairingNorm_reverse]
  rfl

variable [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)

theorem Exchange.regular_dim :
    restrictedDimension (Retract.refl (𝟙_ C)) (Retract.refl (𝟙_ C)) E.property =
      E.categoricalDim := by
  rw [E.categoricalDim_eq_sum (simpleDoubleDualIso ℂ),← Finset.sum_subtype _
    (by simp : ∀ i, i ∈ Finset.univ.filter E.mem ↔ E.mem i)
    (fun i => squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i)),Finset.sum_filter]
  unfold restrictedDimension
  refine Finset.sum_congr (by ext; simp) fun i _ => ?_
  refine if_congr (E.simple_rep i) ?_ rfl
  rw [blockNorm,regular_norm,squaredNormOfIso_independent ℂ _ (simpleDoubleDualIso ℂ i)]

include global in
theorem LocalTrace.regular_of_global (X : C) [Simple X] (h : E.property (X ⊗ (Xᘁ : C)))
    (s : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (E.categoricalDim / (Real.sqrt (squaredNormOfIso ℂ s).re : ℂ)) := by
  let u := Retract.refl (𝟙_ C)
  have b (W : C) : block u u W := by
    change IsIso (𝟙 (𝟙_ C) ▷ W) ∧ IsIso (W ◁ 𝟙 (𝟙_ C))
    rw [id_whiskerRight,whiskerLeft_id]
    constructor <;> infer_instance
  have d : OrbitData u u X E.property :=
    ⟨b X,fun W _ => b W,E.property.prop_unit,h,fun a => (E.isTensor.dual a).2⟩
  rw [← Palcoux.squared_iff_positive_root,← Exchange.regular_dim,← Exchange.regular_norm]
  exact d.divides global s

end Regular

namespace Local
open External
variable (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary)
include eg pure sec inj

/-- Theorem 1.4 with the same four external inputs as Theorem 1.1. -/
theorem theorem1_4_of_references {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    [Fintype (SimpleClass (Block u u))] (E : ClosedSimpleClasses ℂ (Block u u))
    {J : A} [Simple J] (hj : block u v J) (h : generated (blockEnd hj) ≤ E)
    (s : J ≅ (doubleDual A).obj J) :
    IsIntegral ℤ (E.categoricalDim ^ 2 / blockNormOfIso ℂ u v s) ∧
    (StrongFrobenius E.Category →
      IsIntegral ℤ (E.fpDim / Real.sqrt (fusionFPDim ℂ (blockEnd hj)))) := by
  have mem := (generated_le_iff E _).mp h
  let K : Block u v := ⟨J,hj⟩
  let : Simple K := @LocalBlock.simple _ _ _ _ _ u v K (inferInstanceAs (Simple J))
  exact ⟨LocalTrace.block_of_global (Palcoux.divisibility_of_references eg pure sec inj)
    E hj mem s,theorem1_4_fp u v E K mem⟩

/-- The positive-root assertion (1.2) in arbitrary fusion categories. -/
theorem equation1_2_of_references {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (X : C) [Simple X] (s : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ ((generated (X ⊗ (Xᘁ : C))).categoricalDim /
      (Real.sqrt (squaredNormOfIso ℂ s).re : ℂ)) ∧
    (StrongFrobenius (generated (X ⊗ (Xᘁ : C))).Category →
      IsIntegral ℤ ((generated (X ⊗ (Xᘁ : C))).fpDim / fusionFPDim ℂ X)) :=
  ⟨LocalTrace.regular_of_global (Palcoux.divisibility_of_references eg pure sec inj)
    _ X (mem_generated _) s,local_fp X⟩

end Local
end CatLib.Frobenius
