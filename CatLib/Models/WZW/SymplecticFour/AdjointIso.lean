/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:38:12 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Adjoint
public import CatLib.FusionCategory.Finiteness.Functors

/-! # Recognizing the adjoint branching object by its multiplicities -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

private theorem hom_add (X A B : S) :
    Module.finrank ℂ (X ⟶ A ⊞ B) =
      Module.finrank ℂ (X ⟶ A) + Module.finrank ℂ (X ⟶ B) :=
  (homToBiconeEquiv ℂ (BinaryBiproduct.bicone A B) biprod.total X).finrank_eq.trans
    (Module.finrank_prod ..)

private theorem hom_rep (i j : Label) :
    Module.finrank ℂ ((labels i).rep ⟶ (labels j).rep) = if i = j then 1 else 0 := by
  classical
  rw [simpleClass_hom_finrank]
  simp

/-- Each of the four integral-weight labels occurs exactly once. -/
theorem adjointCarrier_finrank (i : Label) :
    Module.finrank ℂ ((labels i).rep ⟶ adjointCarrier) =
      if i = empty ∨ i = rectangle ∨ i = adjointWeight ∨ i = adjointComplement then 1 else 0 := by
  let u : 𝟙_ S ≅ (labels empty).rep := (fusionUnitClassRepIso ℂ).symm ≪≫
    eqToIso (congrArg SimpleClass.rep labels_empty.symm)
  rw [adjointCarrier, hom_add, hom_add, hom_add, J,
    (Linear.homCongr ℂ (Iso.refl (labels i).rep) u).finrank_eq,
    hom_rep, hom_rep, hom_rep, hom_rep]
  exact (show ∀ j : Label, (if j = empty then 1 else 0) + (if j = rectangle then 1 else 0) +
    ((if j = adjointWeight then 1 else 0) + (if j = adjointComplement then 1 else 0)) =
    if j = empty ∨ j = rectangle ∨ j = adjointWeight ∨ j = adjointComplement then 1 else 0
    by decide +kernel) i

/-- A multiplicity-free object with precisely these four constituents
is isomorphic to the adjoint branching object. -/
theorem iso_adjointCarrier_of_finrank (A : S)
    (h : ∀ i : Label, Module.finrank ℂ ((labels i).rep ⟶ A) =
      if i = empty ∨ i = rectangle ∨ i = adjointWeight ∨ i = adjointComplement then 1 else 0) :
    Nonempty (A ≅ adjointCarrier) := by
  let := SimpleClass.fintype ℂ S
  refine ⟨(IsMultifusionCategory.semisimple (k := ℂ) A).isoOfHomDimensions ℂ
    (IsMultifusionCategory.semisimple (k := ℂ) adjointCarrier) ?_⟩
  intro j
  obtain ⟨i, rfl⟩ := labels.surjective j
  exact (h i).trans (adjointCarrier_finrank i).symm

end CatLib.WZW.SymplecticFour
