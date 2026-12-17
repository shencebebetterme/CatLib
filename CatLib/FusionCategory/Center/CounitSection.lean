/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:06:10 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionTrace

/-! # The unit-supported section of central induction

Under the end equivalence, the section of the counit is the natural family supported
on the tensor unit. Evaluating this family on simple objects computes its trace.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

section Induction
variable (k : Type*) [Field k] [IsAlgClosed k]
  {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory k D] [Fintype (SimpleClass D)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The natural family which moves the inducing object across a copy of the
unit and which vanishes on the other simple representatives. -/
def unitFamily (V : D) : tensorLeft V ⟶ tensorRight V := by
  classical
  refine (natTransSimpleEquiv k (tensorLeft V) (tensorRight V)).symm ?_
  intro i
  by_cases hi : i = fusionUnitClass k
  · subst i
    let e := fusionUnitClassRepIso (C := D) k
    exact V ◁ e.hom ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ e.inv ▷ V
  · exact 0

omit [Fintype (SimpleClass D)] in
theorem unitFamily_app_unit (V : D) :
    (unitFamily k V).app (𝟙_ D) = (ρ_ V).hom ≫ (λ_ V).inv := by
  classical
  let e := fusionUnitClassRepIso (C := D) k
  have hr : (unitFamily k V).app (fusionUnitClass k).rep =
      V ◁ e.hom ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ e.inv ▷ V := by
    unfold unitFamily
    change (natTransSimpleEquiv k (tensorLeft V) (tensorRight V)
      ((natTransSimpleEquiv k (tensorLeft V) (tensorRight V)).symm _)) _ = _
    rw [Equiv.apply_symm_apply]
    simp [e]
  apply (cancel_epi (V ◁ e.hom)).mp
  have h := (unitFamily k V).naturality e.hom
  change V ◁ e.hom ≫ _ = _ ≫ e.hom ▷ V at h
  rw [h, hr]
  simp [← comp_whiskerRight]

omit [Fintype (SimpleClass D)] in
theorem unitFamily_app_other (V S : D) [Simple S] (hne : SimpleClass.of S ≠ fusionUnitClass k) :
    (unitFamily k V).app S = 0 := by
  classical
  let e := SimpleClass.repOfIso S
  have hr : (unitFamily k V).app (SimpleClass.of S).rep = 0 := by
    unfold unitFamily
    change (natTransSimpleEquiv k (tensorLeft V) (tensorRight V)
      ((natTransSimpleEquiv k (tensorLeft V) (tensorRight V)).symm _)) _ = _
    rw [Equiv.apply_symm_apply]
    simp [hne]
  apply (cancel_epi (V ◁ e.hom)).mp
  have h := (unitFamily k V).naturality e.hom
  change V ◁ e.hom ≫ _ = _ ≫ e.hom ▷ V at h
  rw [h, hr, zero_comp, comp_zero]

/-- The unit-supported component of the end gives a canonical section of the counit. -/
def endCounitSection (V : D) : V ⟶ inductionEnd V :=
  (inductionEndEquiv k _ _).symm (unitFamily k V)

theorem endCounitSection_counit (V : D) : endCounitSection k V ≫ endCounit k V = 𝟙 V := by
  have h : (inductionEndEquiv k V V (endCounitSection k V)).app (𝟙_ D) =
      (ρ_ V).hom ≫ (λ_ V).inv := by
    rw [endCounitSection, Equiv.apply_symm_apply, unitFamily_app_unit]
  rw [inductionEndEquiv_app] at h
  change endCounitSection k V ≫ (ρ_ _).inv ≫ (endEvaluation k V).app (𝟙_ D) ≫ (λ_ V).hom = _
  rw [rightUnitor_inv_naturality_assoc, ← Category.assoc ((endCounitSection k V) ▷ _), h]
  simp

/-- For a nonunit self-dual simple, the counit summand contributes zero to
the first inverse twist trace of induction. -/
theorem endCounitSection_trace_zero (V : D) [Simple (Vᘁ : D)]
    (hne : SimpleClass.of (Vᘁ : D) ≠ fusionUnitClass k) :
    leftQuantumTrace (endCounitSection k V ≫ centerDrinfeld (centralInductionObj k V) ≫
      (doubleDual D).map (endCounit k V)) = 0 := by
  apply End.ext
  rw [endCounit_trace_block, endCounitSection, Equiv.apply_symm_apply, unitFamily_app_other k V _ hne]
  simp

/-- The counit and its canonical section give the actual unit projection
in the direct sum of conjugates, including its normalization. -/
theorem endCounit_section_projection (V : D) :
    let W := fun i : SimpleClass D => (i.rep ⊗ V) ⊗ i.repᘁ
    endCounit k V ≫ endCounitSection k V =
      biproduct.π W (fusionUnitClass k) ≫ biproduct.ι W (fusionUnitClass k) := by
  classical
  intro W
  let E := inductionEnd V
  let q := endCounit k V ≫ endCounitSection k V
  let H := inductionEndEquiv k E V q
  have hH (A : D) : H.app A = endCounit k V ▷ A ≫ (unitFamily k V).app A := by
    change (inductionEndEquiv k _ _ (endCounit k V ≫ endCounitSection k V)).app A = _
    rw [inductionEndEquiv_precomp]
    change _ ≫ (inductionEndEquiv k V V ((inductionEndEquiv k V V).symm _)).app A = _
    rw [Equiv.apply_symm_apply]
    rfl
  have one : H.app (𝟙_ D) = (endEvaluation k V).app (𝟙_ D) := by
    rw [hH, unitFamily_app_unit, ← Category.assoc, rightUnitor_naturality]
    simp [endCounit, endEvaluation]
  have rel (i : SimpleClass D) (a b : E ⟶ E) (h : (inductionEndEquiv k E V a).app i.rep =
      (inductionEndEquiv k E V b).app i.rep) : a ≫ biproduct.π W i = b ≫ biproduct.π W i :=
    (tensorRightHomEquiv E i.rep (i.repᘁ) (i.rep ⊗ V)).symm.injective
      ((inductionEndEquiv_app_rep k a i).symm.trans (h.trans (inductionEndEquiv_app_rep k b i)))
  apply biproduct.hom_ext
  intro i
  change q ≫ biproduct.π W i =
    (biproduct.π W (fusionUnitClass k) ≫ biproduct.ι W (fusionUnitClass k)) ≫ biproduct.π W i
  by_cases hi : i = fusionUnitClass k
  · subst i
    let u := fusionUnitClassRepIso (C := D) k
    have e : H.app (fusionUnitClass k).rep = (endEvaluation k V).app (fusionUnitClass k).rep := by
      apply (cancel_mono (u.hom ▷ V)).mp
      exact ((H.naturality u.hom).symm.trans ((congrArg (E ◁ u.hom ≫ ·) one).trans
        ((endEvaluation k V).naturality u.hom)))
    have eq := rel (fusionUnitClass k) q (𝟙 _) e
    simpa [q] using eq
  · have e : H.app i.rep = 0 := by
      rw [hH, unitFamily_app_other k V i.rep (by simpa using hi), comp_zero]
    have ez : (inductionEndEquiv k E V (0 : E ⟶ E)).app i.rep = 0 := by
      rw [inductionEndEquiv_app_rep, zero_comp]
      simp [tensorRightHomEquiv]
    have eq := rel i q 0 (e.trans ez.symm)
    simpa [q, hi, Ne.symm hi] using eq

end Induction
end CatLib.FusionCenter
