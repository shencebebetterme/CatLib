/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:47:26 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.TensorQuotient
public import CatLib.TensorCategory.Module.SeparableAlgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Splitting the balanced quotient over a separable algebra

If the action on `M` has an `A`-linear section `i : M ⟶ M ⊗ A`,
the balanced quotient `q : M ⊗ N ⟶ M ⊗_A N` splits. On `M ⊗ N`
its projector is `(1 ⊗ λ_N) α (i ⊗ 1)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A]
  (M N : RightModules A) (i : M ⟶ (rightModuleMonad A).free.obj M.A)

/-- Split the first action and apply the second, `p(m,n) = Σ m₀ ⊗ (m₁ · n)`. -/
def balancedProjector : M.A ⊗ N.A ⟶ M.A ⊗ N.A :=
  i.f ▷ N.A ≫ (α_ M.A A N.A).hom ≫ M.A ◁ N.action.braidedLeftAction

theorem balancedProjector_balanced :
    M.a ▷ N.A ≫ balancedProjector M N i =
      (α_ M.A A N.A).hom ≫ M.A ◁ N.action.braidedLeftAction ≫ balancedProjector M N i := by
  let l := N.action.braidedLeftAction
  have lin : M.a ≫ i.f = i.f ▷ A ≫ (α_ M.A A A).hom ≫ M.A ◁ μ[A] := i.h.symm
  unfold balancedProjector
  rw [← comp_whiskerRight_assoc, lin]
  calc
    _ = (i.f ▷ A) ▷ N.A ≫ (α_ M.A A A).hom ▷ N.A ≫ (α_ M.A (A ⊗ A) N.A).hom ≫
          M.A ◁ (μ[A] ▷ N.A ≫ l) := by dsimp only [l]; monoidal
    _ = _ := by
      dsimp only [l]
      rw [N.action.braidedLeftAction_assoc]
      erw [whisker_exchange_assoc i.f N.action.braidedLeftAction]
      monoidal

/-- A section `ρ_M i = 1` makes the balanced endomorphism idempotent before taking any colimit. -/
theorem balancedProjector_idem (split : i.f ≫ M.a = 𝟙 M.A) :
    balancedProjector M N i ≫ balancedProjector M N i = balancedProjector M N i := by
  conv_lhs => lhs; unfold balancedProjector
  simp only [Category.assoc]
  rw [← balancedProjector_balanced,
    ← comp_whiskerRight_assoc, split, id_whiskerRight, Category.id_comp]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The section `j : U(M ⊗_A N) ⟶ M ⊗ N` is induced by the balanced projector. -/
def tensorSection : (M ⊗ N).A ⟶ M.A ⊗ N.A :=
  tensorDesc M N (balancedProjector M N i) (balancedProjector_balanced M N i)

@[reassoc] theorem quotient_section :
    tensorQuotient M N ≫ tensorSection M N i = balancedProjector M N i :=
  tensorQuotient_desc ..

@[reassoc] theorem section_quotient (split : i.f ≫ M.a = 𝟙 M.A) :
    tensorSection M N i ≫ tensorQuotient M N = 𝟙 _ := by
  apply (cancel_epi (tensorQuotient M N)).mp
  rw [quotient_section_assoc, Category.comp_id]
  unfold balancedProjector
  simp only [Category.assoc]
  rw [← tensorQuotient_balanced, ← comp_whiskerRight_assoc, split, id_whiskerRight, Category.id_comp]

/-- For separable `A`, each quotient map `M ⊗ N ⟶ U(M ⊗_A N)` is a split epimorphism. -/
theorem isSplitEpi_tensorQuotient (h : IsSeparableAlgebraObject A) : IsSplitEpi (tensorQuotient M N) := by
  obtain ⟨s, hs, split⟩ := h
  let e := (rightModuleSeparation s hs split).freeRetract M
  exact IsSplitEpi.mk' ⟨tensorSection M N e.i, section_quotient M N e.i (congrArg Monad.Algebra.Hom.f e.retract)⟩

end CatLib.RightModules
