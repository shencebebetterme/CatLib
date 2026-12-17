/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:22:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SeparateColumns

/-! # Positive-degree exactness from local freeness

The simple-column sections assemble into a morphism of ind-objects.
Its compatibility with every invariant gives the required right
linearity on the selected subalgebra. This proves exactness without
assuming flatness away from the chosen localization.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory MonObj Limits Hochschild
open scoped IndTensor TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
attribute [local instance] scalarTower_columns tensorLeft_isLeftAdjoint_ind
    tensorRight_isLeftAdjoint_ind bimodAbelian

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)
local notation "B" => total X
local notation "P" => Bimod.regular (Mon.mk (total X))
local notation "T" => Bar.step (total X) (Bimod.regular (Mon.mk (total X)))
local notation "J" => Ind.yoneda (C := C)
local notation "R" => InvariantAlgebra X

theorem section_of_free (S : Submonoid R) (h : BaseColumns.GeneratedFreely X (Localization S)) :
    ∃ (s : S) (v : B ⟶ B ⊗ B), v ≫ B ◁ unitPart B = v ∧
      v ≫ μ[B] = Invariant.left B P (scalarPoint X s.val) ∧
      ∀ b : 𝟙_ (Ind C) ⟶ B, Invariant.right B P b ≫ v = v ≫ Invariant.right B T b := by
  obtain ⟨s,hs⟩ := BaseColumns.simple_sections X S h
  choose l hl using hs
  let g := fun i : SimpleClass C => (separate X i.rep).comp
    (((l i).restrictScalars ℂ).comp (columnsEquiv X i.rep).symm.toLinearMap)
  obtain ⟨v,hv⟩ := ind_exists_of_simple_points ℂ (X := B) (Y := B ⊗ B) g
  have eq (i : SimpleClass C) (x : ColumnModule X i.rep) :
      columnsEquiv X i.rep x ≫ v = separate X i.rep (l i x) := by
    rw [hv]
    change separate X i.rep (l i ((columnsEquiv X i.rep).symm (columnsEquiv X i.rep x))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨s,v,?_,?_,?_⟩
  · apply ind_simple_ext ℂ
    intro i x
    obtain ⟨y,rfl⟩ := (columnsEquiv X i.rep).surjective x
    rw [← Category.assoc, eq, separate_selected]
  · apply ind_simple_ext ℂ
    intro i x
    obtain ⟨y,rfl⟩ := (columnsEquiv X i.rep).surjective x
    rw [← Category.assoc, eq, separate_mul, hl, regular_left, outer_left]
  · intro b
    obtain ⟨r,rfl⟩ := (columnsEquiv X (𝟙_ C)).surjective b
    apply ind_simple_ext ℂ
    intro i x
    obtain ⟨y,rfl⟩ := (columnsEquiv X i.rep).surjective x
    change columnsEquiv X i.rep y ≫ Invariant.right B P (scalarPoint X r) ≫ v =
      columnsEquiv X i.rep y ≫ v ≫ Invariant.right B T (scalarPoint X r)
    have t := regular_left X i.rep r y
    rw [outer_left, Invariant.regular] at t
    rw [← Category.assoc, ← t, eq, map_smul, separate_smul, ← Category.assoc, eq]

theorem middleExact_of_free (S : Submonoid R) (h : BaseColumns.GeneratedFreely X (Localization S)) :
    MiddleExactAt X S := by
  obtain ⟨s,v,hv,hm,hr⟩ := section_of_free X S h
  exact middleExact_of_section X S s v hv hm hr

open ColoredBraid
variable (p : PivotalStructure C) {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "Q" => (⨁ F)

theorem localLifting_of_free_split
    (h : ∀ (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal], ¬ fullIdeal F ≤ m →
      BaseColumns.GeneratedFreely Q (Localization.AtPrime m) ∧ SplitAt Q m.primeCompl) :
    Dilation.LocalLifting F p := by
  apply localLifting_of_middle p F
  intro m hm ha
  exact ⟨middleExact_of_free Q _ (h m ha).1, (h m ha).2⟩

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
