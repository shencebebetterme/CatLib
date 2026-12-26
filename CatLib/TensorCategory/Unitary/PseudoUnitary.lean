/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 09:16:38 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PseudoUnitary
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.TensorCategory.Unitary.Modular

/-! # Positive pivotal dimensions and pseudo-unitarity

Positive real pivotal dimensions give a positive character of the fusion table.
Its value on each basis element is the Frobenius–Perron dimension. For a spherical
pivot, summing the squares gives pseudo-unitarity. The positive ribbon trace of a
unitary ribbon fusion category supplies such a pivot.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib
open FusionCenter

variable {C : Type*} [Category* C]

section Pivotal
variable [FusionCategory ℂ C] (p : PivotalStructure C)

/-- When the pivotal dimensions of simples are positive real numbers, each equals
the Frobenius–Perron dimension of that simple. -/
theorem PivotalStructure.dimension_eq_fpDim_of_positive
    (h : ∀ i : SimpleClass C, ∃ d : ℝ, 0 < d ∧ pivotalDimension ℂ p i.rep = (d : ℂ))
    (i : SimpleClass C) : pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ) := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  choose d positive dimension using h
  let e := (Fintype.equivFin (SimpleClass C)).symm
  have ch : (categoryTable ℂ e).DimensionCharacter (fun a => d (e a)) := by
    refine ⟨fun a => positive _, fun a b => ?_⟩
    have mult : pivotalDimension ℂ p (e a).rep * pivotalDimension ℂ p (e b).rep =
        ∑ j : SimpleClass C, (fusionMultiplicity ℂ (e a).rep (e b).rep j.rep : ℂ) *
          pivotalDimension ℂ p j.rep :=
      (pivotalDimension_tensor ℂ p _ _).symm.trans (pivotalDimension_sum_simples ℂ p _)
    rw [← e.sum_comp] at mult
    simp only [dimension] at mult
    exact_mod_cast mult
  obtain ⟨a, rfl⟩ := e.surjective i
  rw [dimension, ← categoryTable_fpDim ℂ e a, ch.fpDim_eq]

/-- Positive real simple dimensions for a spherical pivot identify the categorical
global dimension with the Frobenius–Perron global dimension. -/
theorem PivotalStructure.isPseudoUnitary_of_positive (hs : p.IsSpherical)
    (h : ∀ i : SimpleClass C, ∃ d : ℝ, 0 < d ∧ pivotalDimension ℂ p i.rep = (d : ℂ)) :
    IsPseudoUnitary C := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  refine ⟨fun i => p.iso.app i.rep, ?_⟩
  unfold categoricalDimOfIso
  rw [fusionGlobalFPDim_eq_sum]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have balanced : Balanced (p.iso.app i.rep) := by
    change p.dim i.rep = leftQuantumTrace (rightAdjointMate (p.iso.inv.app i.rep))
    exact (hs i.rep).trans (congrArg leftQuantumTrace
      (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) i.rep))
  rw [squaredNorm_of_balanced ℂ balanced, Complex.ofReal_pow]
  exact congrArg (· ^ 2) (p.dimension_eq_fpDim_of_positive h i)

end Pivotal

/-- A unitary ribbon fusion category is pseudo-unitary. Both structures use its
specified complex fusion category. -/
@[instance_reducible] instance (priority := 100)
    UnitaryRibbonFusionCategory.toPseudoUnitaryFusionCategory [M : UnitaryRibbonFusionCategory C] :
    PseudoUnitaryFusionCategory C := by
  letI : FusionCategory ℂ C := M.toFusionCategory
  apply PseudoUnitaryFusionCategory.ofExisting C
  apply M.ribbon.toBraidingTwist.toPivotal.isPseudoUnitary_of_positive M.ribbon.isSpherical
  intro i
  obtain ⟨d, positive, hd⟩ := UnitaryRibbonFusionCategory.dimension_positive i.rep
  refine ⟨d, positive, ?_⟩
  apply Eq.trans _ hd
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
  exact End.ext ((M.ribbon.toBraidingTwist.toPivotal.leftTrace_id i.rep).symm.trans
    (M.ribbon.leftTrace_eq_trace (𝟙 i.rep)))

end CatLib
