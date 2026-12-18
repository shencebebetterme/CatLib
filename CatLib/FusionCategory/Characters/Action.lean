/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:47:42 +08:00
-/
module

public import CatLib.TensorCategory.Center.InductionRanks

/-! # The universal action of the adjoint algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

open CentralEnd
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

/-- The action on X obtained by crossing and applying the counit. -/
def adjointAction (X : C) : (I.obj (𝟙_ C)).1 ⊗ X ⟶ X :=
  ((I.obj (𝟙_ C)).2.β X).hom ≫ X ◁ a.counit.app (𝟙_ C) ≫ (ρ_ X).hom

/-- Explicit evaluation of the representing equivalence of the induction end. -/
theorem inductionHomEquiv_app (T V : C) (f : T ⟶ (I.obj V).1) (X : C) :
    (inductionHomEquiv k a T V f).app X =
      f ▷ X ≫ ((I.obj V).2.β X).hom ≫ X ◁ a.counit.app V := by
  let E (W : C) := (exists_end k W).choose
  let ev (W : C) := (exists_end k W).choose_spec.choose
  have bij (W : C) := (exists_end k W).choose_spec.choose_spec
  let P := ofBijective E ev bij
  change (((𝟙 T ≫ f) ≫ inductionComparison P a V) ▷ X) ≫ (P.ev V).app X = _
  rw [id_comp, comp_whiskerRight, assoc, inductionComparison, endLift_evaluation]

theorem inductionHomEquiv_action (T : C) (f : T ⟶ (I.obj (𝟙_ C)).1) (X : C) :
    (inductionHomEquiv k a T (𝟙_ C) f).app X ≫ (ρ_ X).hom =
      f ▷ X ≫ adjointAction k a X := by
  rw [inductionHomEquiv_app, assoc, assoc, adjointAction]

variable (P : SimpleProjectiveCovers C) (split : IsSplit k C) (T : C) [Projective T]

private def sectionAt (i : SimpleClass C) :=
  let := (P.isCover i).epi
  let := projective_tensor_right T i.rep
  let : Epi (T ◁ P.π i) := inferInstanceAs (Epi ((tensorLeft T).map (P.π i)))
  Projective.factorThru (𝟙 (T ⊗ i.rep)) (T ◁ P.π i)

/-- Coordinates on the end at a projective parameter. Their projections
to the heads of the covers are precisely the actions on simples. -/
def actionCoordinates :
    (T ⟶ (I.obj (𝟙_ C)).1) ≃ₗ[k] (∀ i : SimpleClass C, T ⊗ i.rep ⟶ P.obj i ⊗ 𝟙_ C) :=
  let := (tensorLeftAdjunction T (Tᘁ)).isRightAdjoint
  (inductionHomEquiv k a T (𝟙_ C)).trans <|
    P.natTransEquiv k split (tensorLeft T) (tensorRight (𝟙_ C))
      (fun i => projective_tensor_right T i.rep)

theorem actionCoordinates_head (f : T ⟶ (I.obj (𝟙_ C)).1) (i : SimpleClass C) :
    actionCoordinates k a P split T f i ≫ (ρ_ _).hom ≫ P.π i =
      f ▷ i.rep ≫ adjointAction k a i.rep := by
  let g := inductionHomEquiv k a T (𝟙_ C) f
  let := (P.isCover i).epi
  let := projective_tensor_right T i.rep
  let : Epi (T ◁ P.π i) := inferInstanceAs (Epi ((tensorLeft T).map (P.π i)))
  have hj : sectionAt k P T i ≫ T ◁ P.π i = 𝟙 _ := Projective.factorThru_comp (𝟙 (T ⊗ i.rep)) (T ◁ P.π i)
  change (sectionAt k P T i ≫ g.app (P.obj i)) ≫ _ = _
  have hn : T ◁ P.π i ≫ g.app i.rep = g.app (P.obj i) ≫ P.π i ▷ 𝟙_ C := g.naturality _
  rw [assoc, ← rightUnitor_naturality, ← assoc (g.app _), ← hn, assoc, ← assoc, ← assoc, hj,
    id_comp]
  exact inductionHomEquiv_action k a T f _

include split P in
/-- Realize arbitrary simultaneous actions on representatives of the simple classes. -/
theorem exists_action (v : ∀ i : SimpleClass C, T ⊗ i.rep ⟶ i.rep) :
    ∃ f : T ⟶ (I.obj (𝟙_ C)).1, ∀ i : SimpleClass C, f ▷ i.rep ≫ adjointAction k a i.rep = v i := by
  let (i : SimpleClass C) := (P.isCover i).epi
  let (i : SimpleClass C) := projective_tensor_right T i.rep
  let e := actionCoordinates k a P split T
  let w (i : SimpleClass C) := Projective.factorThru (v i) (P.π i) ≫ (ρ_ _).inv
  refine ⟨e.symm w, fun i => ?_⟩
  rw [← actionCoordinates_head k a P split T, show actionCoordinates k a P split T = e from rfl,
    e.apply_symm_apply]
  simp [w]

end CatLib.FusionCenter
