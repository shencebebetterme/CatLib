/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:38:04 +08:00
-/
module

public import CatLib.FusionCategory.ColumnPairing
public import CatLib.FusionCategory.Dimension.CategoricalCentralizer
public import CatLib.FusionCategory.CentralizerRows
public import CatLib.Modular.NormalizedDual

/-! # The nonzero pairings between centralizer components (EGNO 8.20.9) -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.BraidedFusionTrace
open scoped Classical MonoidalLeftAction
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
variable (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)
local notation "D" => centralizerClasses k S.property
local notation "T" => (⊤ : ClosedSimpleClasses k C)
local instance : MonoidalLeftAction (D).Category C := TensorFunctor.leftAction (D).property.ι

/-- The centralizer is closed under duality, so the weighted row for a dual agrees with
the weighted column for the original simple. -/
theorem weightedRow_dual (i : SimpleClass C) :
    S.weightedRow ψ (i.repᘁ : C) = S.weightedColumn ψ i.rep := by
  let := simple_rightDual k i.rep
  let e : (fusionDualClass k i).rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
  rw [S.weightedRow_eq_column]
  have eq : S.weightedColumn ψ (i.repᘁ : C) = S.weightedColumn ψ (fusionDualClass k i).rep :=
    Finset.sum_congr rfl fun x _ => congrArg (_ * ·) (normalizedS_congr k ψ (Iso.refl _) e.symm)
  have h : S.centralizer.mem (fusionDualClass k i) ↔ S.centralizer.mem i :=
    ⟨fun t => (fusionDualClass_involutive k i) ▸ S.centralizer.dual _ t, S.centralizer.dual i⟩
  rw [eq, S.weightedColumn_eq_ite, S.weightedColumn_eq_ite, if_congr h rfl rfl]

/-- Within one component, replacing the second simple preserves the pairing. -/
theorem columnPair_eq_of_component (a y z : SimpleClass C) (h : y ∈ simpleActionOrbit (D).Category z) :
    S.columnPair ψ a.rep y.rep = S.columnPair ψ a.rep z.rep := by
  apply Finset.sum_congr rfl
  intro x _
  have dx := S.rightDual_mem ((S.simple_rep x.val).mpr x.property)
  let := simple_rightDual k x.val.rep
  rw [← normalizedS_rightDual, ← normalizedS_rightDual,
    S.normalizedS_eq_on_component_of_supported ψ y z h dx]

/-- Summing over all second labels detects the dimension of the transparent part of S.
This sum is independent of the first simple label. -/
theorem sum_columnPair (y : SimpleClass C) :
    ∑ z : (T).Label, squaredNormOfIso k (ψ.app z.val.rep) * S.columnPair ψ y.rep z.val.rep =
      (S ⊓ (T).centralizer).categoricalDim * (T).categoricalDim := by
  rw [← S.sum_weightedColumn T ψ]
  unfold columnPair
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have factor : (∑ z : (T).Label, squaredNormOfIso k (ψ.app z.val.rep) *
      (squaredNormOfIso k (ψ.app x.val.rep) *
        (normalizedS k ψ x.val.rep y.rep * normalizedS k ψ x.val.rep (z.val.repᘁ : C)))) =
      (squaredNormOfIso k (ψ.app x.val.rep) * normalizedS k ψ x.val.rep y.rep) *
        (T).weightedRow ψ (x.val.repᘁ : C) := by
    unfold weightedRow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [normalizedS_rightDual]
    ring
  rw [factor, weightedRow_dual, weightedColumn_eq_ite]
  split_ifs with h
  · rw [normalizedS_eq_one_of_centralizes ψ _ _ (h y.rep (fun _ _ => True.intro)), mul_one]
  · simp

/-- In characteristic zero the restricted columns pair to zero precisely when
the corresponding simple objects belong to different centralizer module components. -/
theorem columnPair_eq_zero_iff [CharZero k] (y z : SimpleClass C) :
    S.columnPair ψ y.rep z.rep = 0 ↔ y ∉ simpleActionOrbit (D).Category z := by
  refine ⟨fun hz hyz => ?_, S.columnPair_zero_of_different_components ψ y z⟩
  have diag := (S.columnPair_eq_of_component ψ y y z hyz).trans hz
  have vanish (w : (T).Label) : S.columnPair ψ y.rep w.val.rep = 0 := by
    by_cases h : y ∈ simpleActionOrbit (D).Category w.val
    · exact (S.columnPair_eq_of_component ψ y y w.val h).symm.trans diag
    · exact S.columnPair_zero_of_different_components ψ y w.val h
  have eq := S.sum_columnPair ψ y
  simp_rw [vanish, mul_zero, Finset.sum_const_zero] at eq
  exact mul_ne_zero (S ⊓ (T).centralizer).categoricalDim_ne_zero (T).categoricalDim_ne_zero eq.symm

end CatLib.ClosedSimpleClasses
