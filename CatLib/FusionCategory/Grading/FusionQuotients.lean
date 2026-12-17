/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:05:31 +08:00
-/
module

public import CatLib.FusionCategory.Grading.WeakSubquotients
public import CatLib.FusionCategory.Grading.SolvableSubquotients

/-! # Quotients with a simple tensor unit

The unique diagonal is the whole fusion category. This gives the usual
quotient statements without a choice of summand or of tensor block.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BlockMorita
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u v w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {D : Type w} [Category.{v} D] [FusionCategory k D]

local notation "p" => (Retract.refl (𝟙_ C))

omit [CharZero k] in
/-- A fusion category and its only diagonal have equivalent centers. -/
theorem HaveEquivalentCenters.unitBlock :
    letI : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    letI := blockFusion k p
    HaveEquivalentCenters k (Block p p) C := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := blockFusion k p
  let I := (block p p).ι
  let : I.EssSurj := ⟨fun X => ⟨⟨X, by
    change IsIso ((𝟙 (𝟙_ C)) ▷ X) ∧ IsIso (X ◁ 𝟙 (𝟙_ C))
    constructor <;> infer_instance⟩,⟨Iso.refl X⟩⟩⟩
  let : I.IsEquivalence := {}
  let : I.Monoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by intros; simp; rfl
    μIso_hom_natural_right := by intros; simp; rfl
    associativity := by intros; simp; rfl
    left_unitality := by
      intro X
      simp
      change _ = (𝟙 _ ▷ X.obj) ≫ (λ_ X.obj).hom
      simp
      rfl
    right_unitality := by
      intro X
      simp
      change _ = (X.obj ◁ 𝟙 _) ≫ (ρ_ X.obj).hom
      simp
      rfl }
  let : I.asEquivalence.functor.Monoidal := inferInstanceAs I.Monoidal
  let : I.asEquivalence.functor.Linear k := inferInstanceAs (I.Linear k)
  exact HaveEquivalentCenters.ofTensorEquivalence I.asEquivalence

variable (F : D ⥤ C) [F.Additive] [F.Monoidal] [IsTensorFunctor k F]

theorem IsSolvableFusion.quotient (h : IsSolvableFusion k D) (dom : IsDominant F) :
    IsSolvableFusion k C := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := blockFusion k p
  exact (HaveEquivalentCenters.unitBlock (C := C) (k := k)).symm.solvable
    (h.quotient_diagonal p F dom)

theorem IsWeaklyGroupTheoreticalFusion.quotient (h : IsWeaklyGroupTheoreticalFusion k D)
    (dom : IsDominant F) : IsWeaklyGroupTheoreticalFusion k C := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := blockFusion k p
  exact (HaveEquivalentCenters.unitBlock (C := C) (k := k)).symm.weaklyGroupTheoretical
    (h.quotient_diagonal p F dom)

end CatLib
