/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.CentralEnd
public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.TensorCategory.Center.EndLift

/-! # Evaluation and lifts for the central induction end

A central object supplies a lift of every map from its underlying object to V
into the representing end. Evaluation at the unit recovers the original map.
-/

@[expose] public section
noncomputable section

namespace CatLib.FusionCenter

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsMultifusionCategory k C] [Fintype (SimpleClass C)]

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts

theorem inductionEndEquiv_app_rep {A V : C} (f : A ⟶ inductionEnd V) (i : SimpleClass C) :
    (inductionEndEquiv k A V f).app i.rep =
      (tensorRightHomEquiv A i.rep (i.repᘁ) (i.rep ⊗ V)).symm
        (f ≫ biproduct.π (fun j : SimpleClass C => (j.rep ⊗ V) ⊗ j.repᘁ) i) := by
  exact congrFun ((natTransSimpleEquiv k (tensorLeft A) (tensorRight V)).apply_symm_apply _) i

/-- The end representation is natural in the source object. -/
theorem inductionEndEquiv_precomp {A B V : C} (f : A ⟶ B) (g : B ⟶ inductionEnd V) :
    inductionEndEquiv k A V (f ≫ g) = (curriedTensor C).map f ≫ inductionEndEquiv k B V g := by
  apply (natTransSimpleEquiv k (tensorLeft A) (tensorRight V)).injective
  funext i
  change (inductionEndEquiv k A V _).app i.rep = (f ▷ i.rep) ≫ (inductionEndEquiv k B V _).app i.rep
  rw [inductionEndEquiv_app_rep, inductionEndEquiv_app_rep, Category.assoc,
    tensorRightHomEquiv_symm_naturality]

/-- The universal family of morphisms from the end. -/
def endEvaluation (V : C) : tensorLeft (inductionEnd V) ⟶ tensorRight V :=
  inductionEndEquiv k _ V (𝟙 _)

theorem inductionEndEquiv_app {A V : C} (g : A ⟶ inductionEnd V) (X : C) :
    (inductionEndEquiv k A V g).app X = (g ▷ X) ≫ (endEvaluation k V).app X := by
  have h := inductionEndEquiv_precomp k g (𝟙 _)
  rw [Category.comp_id] at h
  exact congrArg (fun a : tensorLeft A ⟶ tensorRight V => a.app X) h

/-- The sum over simple conjugates realizes the general central end. Keeping
the original equivalence here preserves its concrete projection formula. -/
def endPresentation : CentralEnd.Presentation C where
  obj := inductionEnd
  ev := endEvaluation k
  homEquiv := inductionEndEquiv k
  homEquiv_app := inductionEndEquiv_app k

/-- Evaluate the universal natural family on the tensor unit. -/
def endCounit (V : C) : inductionEnd V ⟶ V :=
  (ρ_ _).inv ≫ (inductionEndEquiv k _ V (𝟙 _)).app (𝟙_ C) ≫ (λ_ V).hom

/-- Lift a map out of a central object to the underlying end. -/
def endLift {V : C} (Z : Center C) (f : Z.1 ⟶ V) : Z.1 ⟶ inductionEnd V :=
  (inductionEndEquiv k _ V).symm (centralFamily Z f)

theorem endLift_counit {V : C} (Z : Center C) (f : Z.1 ⟶ V) :
    endLift k Z f ≫ endCounit k V = f :=
  CentralEnd.endLift_counit (endPresentation k) Z f

/-- Lifting commutes with precomposition by a morphism of central objects. -/
theorem endLift_natural {V : C} {Z W : Center C} (g : W ⟶ Z) (f : Z.1 ⟶ V) :
    endLift k W (g.f ≫ f) = g.f ≫ endLift k Z f :=
  CentralEnd.endLift_natural (endPresentation k) g f

/-- The right adjoint's counit induces a canonical comparison to the end. -/
def inductionComparison {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) (V : C) :
    (I.obj V).1 ⟶ inductionEnd V := endLift k (I.obj V) (adj.counit.app V)

theorem inductionComparison_counit {I : C ⥤ Center C} (adj : Center.forget C ⊣ I) (V : C) :
    inductionComparison k adj V ≫ endCounit k V = adj.counit.app V :=
  CentralEnd.inductionComparison_counit (endPresentation k) adj V

/-- On every central test object the comparison sends the adjunct of a map to
its canonical lift into the end. -/
theorem adjunct_inductionComparison {I : C ⥤ Center C} (adj : Center.forget C ⊣ I)
    {Z : Center C} {V : C} (f : Z.1 ⟶ V) :
    ((adj.homEquiv Z V) f).f ≫ inductionComparison k adj V = endLift k Z f :=
  CentralEnd.adjunct_inductionComparison (endPresentation k) adj f

end CatLib.FusionCenter
