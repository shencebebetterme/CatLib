/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 14:37:39 +08:00
-/
module

public import CatLib.FusionCategory.Equivalence
public import CatLib.FusionCategory.Dimension.NormalizedTrace
public import CatLib.TensorCategory.Pivotal.PivotalTensor
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Keeping presentations under tensor products and duality

A presentation adds a label to each object. Morphisms are those between
the underlying objects. The label of a tensor product, of the tensor unit
and of either dual can be specified independently. Evaluation then preserves
all the structural morphisms and the pivotal trace.

This unifies Ce Shen's constructions for sum frames and marked words in
`Frobenius.PresentedWords`, `PresentedFusion`, `TargetTags` and `TargetRigid`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter Limits
set_option backward.isDefEq.respectTransparency false

/-- Presentations with chosen lifts of tensor products and both duals.
The section witnesses that every object has a presentation. -/
structure ObjectPresentation (k : Type*) [Field k] (C : Type*) [Category* C]
    [FusionCategory k C] where
  Label : C → Type*
  choose : ∀ X, Label X
  unit : Label (𝟙_ C)
  tensor : ∀ {X Y}, Label X → Label Y → Label (X ⊗ Y)
  right : ∀ {X}, Label X → Label (Xᘁ : C)
  left : ∀ {X}, Label X → Label (ᘁX : C)

namespace ObjectPresentation
variable {k C : Type*} [Field k] [Category* C] [FusionCategory k C] (P : ObjectPresentation k C)

def forget (x : Σ X, P.Label X) : C := x.1

abbrev Obj := InducedCategory C (forget P)

abbrev eval : Obj P ⥤ C := inducedFunctor (forget P)

def tag (X : C) (x : P.Label X) : Obj P := Sigma.mk X x

def label (x : Obj P) : P.Label ((eval P).obj x) :=
  (show Σ X, P.Label X from x).2

instance essSurj : (eval P).EssSurj where
  mem_essImage X := ⟨tag P X (P.choose X), ⟨Iso.refl X⟩⟩

instance tensorStruct : MonoidalCategoryStruct (Obj P) where
  tensorObj x y := tag P _ (P.tensor (label P x) (label P y))
  tensorUnit := tag P _ P.unit
  whiskerLeft x _ _ f := InducedCategory.homMk ((eval P).obj x ◁ f.hom)
  whiskerRight f y := InducedCategory.homMk (f.hom ▷ (eval P).obj y)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  associator x y z := InducedCategory.isoMk (α_ ((eval P).obj x) ((eval P).obj y) ((eval P).obj z))
  leftUnitor x := InducedCategory.isoMk (λ_ ((eval P).obj x))
  rightUnitor x := InducedCategory.isoMk (ρ_ ((eval P).obj x))

def strictData : Monoidal.InducingFunctorData (eval P) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by intros; simp; erw [Category.id_comp]; rfl
  whiskerRight_eq := by intros; simp; erw [Category.id_comp]; rfl
  tensorHom_eq := by intros; simp; erw [Category.id_comp]; rfl
  associator_eq := by intros; simp; erw [Category.id_comp,id_whiskerRight,Category.id_comp]; rfl
  leftUnitor_eq := by intros; simp; erw [Category.id_comp,id_whiskerRight,Category.id_comp]; rfl
  rightUnitor_eq := by intros; simp; erw [Category.id_comp,whiskerLeft_id,Category.id_comp]; rfl

instance monoidal : MonoidalCategory (Obj P) := Monoidal.induced (eval P) (strictData P)

instance strict : (eval P).Monoidal := Monoidal.fromInducedMonoidal _ (strictData P)

instance isEquivalence : (eval P).IsEquivalence := {}

abbrev equivalence : Obj P ≌ C := (eval P).asEquivalence

theorem eval_tensor {X Y U V : Obj P} (f : X ⟶ Y) (g : U ⟶ V) :
    (eval P).map (f ⊗ₘ g) = (eval P).map f ⊗ₘ (eval P).map g := rfl

/-- Evaluation creates the pairing, with the given presentations of the duals. -/
@[instance_reducible] def liftPair (X Y : Obj P) [ExactPairing ((eval P).obj X) ((eval P).obj Y)] :
    ExactPairing X Y where
  coevaluation' := InducedCategory.homMk (η_ ((eval P).obj X) ((eval P).obj Y))
  evaluation' := InducedCategory.homMk (ε_ ((eval P).obj X) ((eval P).obj Y))
  coevaluation_evaluation' := InducedCategory.hom_ext
    (ExactPairing.coevaluation_evaluation ((eval P).obj X) ((eval P).obj Y))
  evaluation_coevaluation' := InducedCategory.hom_ext
    (ExactPairing.evaluation_coevaluation ((eval P).obj X) ((eval P).obj Y))

instance rigid : RigidCategory (Obj P) where
  rightDual X := {
    rightDual := tag P _ (P.right (label P X))
    exact := by
      letI : ExactPairing ((eval P).obj X)
          ((eval P).obj (tag P _ (P.right (label P X)))) :=
        HasRightDual.exact (X := (eval P).obj X)
      exact liftPair P _ _ }
  leftDual X := {
    leftDual := tag P _ (P.left (label P X))
    exact := by
      letI : ExactPairing ((eval P).obj (tag P _ (P.left (label P X))))
          ((eval P).obj X) :=
        HasLeftDual.exact (Y := (eval P).obj X)
      exact liftPair P _ _ }

instance fusion : FusionCategory k (Obj P) := by
  let e := equivalence P
  letI : e.functor.Additive := inferInstanceAs (eval P).Additive
  letI : e.functor.Linear k := inferInstanceAs ((eval P).Linear k)
  letI : e.functor.Monoidal := strict P
  exact FusionCategory.ofEquivalenceWithRigid k e

/-- Lift the pivotal comparison through the strict evaluation functor. -/
@[instance_reducible] def pivot (p : PivotalStructure C) : PivotalStructure (Obj P) where
  iso := NatIso.ofComponents (fun X => InducedCategory.isoMk (p.iso.app ((eval P).obj X)))
    (fun f => InducedCategory.hom_ext (p.iso.hom.naturality ((eval P).map f)))
  tensor X Y := InducedCategory.hom_ext (p.tensor ((eval P).obj X) ((eval P).obj Y))

/-- The scalar trace can be computed before forgetting the presentation. -/
theorem trace (p : PivotalStructure C) {X : Obj P} (f : X ⟶ X) :
    comparisonTrace k (pivot P p).iso X f =
      comparisonTrace k p.iso ((eval P).obj X) ((eval P).map f) := by
  apply (TensorCategory.unitEndEquiv C k).injective
  apply End.ext
  change quantumDimension k (f ≫ (pivot P p).iso.hom.app X) • 𝟙 (𝟙_ C) =
    quantumDimension k ((eval P).map f ≫ p.iso.hom.app ((eval P).obj X)) • 𝟙 (𝟙_ C)
  have e := congrArg ((eval P).map) (quantumDimension_asHom k (f ≫ (pivot P p).iso.hom.app X))
  rw [Functor.map_smul,(eval P).map_id] at e
  exact e.symm.trans (quantumDimension_asHom k _)

end ObjectPresentation
end CatLib
