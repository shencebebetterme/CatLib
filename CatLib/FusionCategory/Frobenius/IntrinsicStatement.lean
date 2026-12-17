/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:15:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReferenceReduction
public import CatLib.FusionCategory.Frobenius.CollisionCover

/-! # Theorem 1.1 without auxiliary double-dual comparisons

The dimension, squared norm and positive norm in the printed statement
are intrinsic. We prove that this formulation is equivalent to CatLib's
statement with arbitrary comparisons, even including the pivotal clause.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Palcoux
open CategoryTheory FusionCenter External
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C]

def globalDim : ℂ := by
  let := SimpleClass.fintype ℂ C
  exact categoricalDimOfIso ℂ (simpleDoubleDualIso (C := C) ℂ)

variable {C} (X : C) [Simple X]

def normSq : ℂ := by
  let := SimpleClass.fintype ℂ C
  exact squaredNormOfIso ℂ (simpleDoubleDualIso ℂ (SimpleClass.of X))

def positiveNorm : ℝ := Real.sqrt (normSq X).re

theorem globalDim_eq (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    globalDim C = categoricalDimOfIso ℂ s := categoricalDimOfIso_independent ℂ _ _

theorem normSq_eq (u : X ≅ (doubleDual C).obj X) : normSq X = squaredNormOfIso ℂ u :=
  squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) _ u

theorem positiveNorm_spec : 0 < positiveNorm X ∧ (positiveNorm X : ℂ) ^ 2 = normSq X := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨r,hr,he⟩ := squaredNormOfIso_positive (simpleDoubleDualIso (C := C) ℂ)
    (SimpleClass.of X)
  change normSq X = (r : ℂ) at he
  rw [positiveNorm,he,Complex.ofReal_re,← Complex.ofReal_pow,Real.sq_sqrt hr.le]
  exact ⟨Real.sqrt_pos.mpr hr,rfl⟩

/-- Exactly the three conclusions, with the pivot quantified inside the last one. -/
def Intrinsic (C : Type*) [Category* C] [FusionCategory ℂ C] : Prop :=
  ∀ (Y : C) [Simple Y],
    IsIntegral ℤ (globalDim C ^ 2 / normSq Y) ∧
    IsIntegral ℤ (globalDim C / (positiveNorm Y : ℂ)) ∧
    ∀ p : PivotalStructure C, IsIntegral ℤ (globalDim C / pivotalDimension ℂ p Y)

theorem intrinsic_iff : Intrinsic C ↔ Divisibility C := by
  constructor
  · intro h s Y _ u
    rw [← globalDim_eq s,← normSq_eq Y u]
    exact (h Y).1
  · intro h Y _
    let := SimpleClass.fintype ℂ C
    let s := simpleDoubleDualIso (C := C) ℂ
    let u : Y ≅ (doubleDual C).obj Y := BalancedCover.comparison.app Y
    rw [positiveNorm,normSq_eq Y u,globalDim_eq s]
    exact ⟨h s Y u,(squared_iff_positive_root _ Y u).mp (h s Y u),fun p => h.pivotal p s Y⟩

theorem theorem11_intrinsic (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) :
    IsIntegral ℤ (globalDim C ^ 2 / normSq X) ∧
    IsIntegral ℤ (globalDim C / (positiveNorm X : ℂ)) ∧
    ∀ p : PivotalStructure C, IsIntegral ℤ (globalDim C / pivotalDimension ℂ p X) :=
  (intrinsic_iff.mpr (divisibility_of_references eg pure sec inj C)) X

/-- One family of charts for each number of points suffices for all colors. -/
theorem theorem11_of_configuration_covers (h : OnConfigurationCovers) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary)
    (D : Type*) [Category* D] [FusionCategory ℂ D] : Intrinsic D :=
  fun Y _ => theorem11_intrinsic Y h.colored pure sec inj

end CatLib.Frobenius.Palcoux
