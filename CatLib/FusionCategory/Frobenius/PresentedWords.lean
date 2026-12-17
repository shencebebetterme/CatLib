/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:25:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumTensor
public import CatLib.FusionCategory.Equivalence
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Keeping the chosen word presentation on each object

Evaluation is a fully faithful, essentially surjective strict tensor
functor. The section only specifies default presentations, including
one for the tensor unit. Products use the actual input presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C]

structure Presentations (k : Type) [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] (L : I → C) where
  frame : ∀ X, SumFrame L X

namespace Presentations

variable (P : Presentations k L)

def forget (_ : Presentations k L) (x : Σ X, SumFrame L X) : C := x.1

abbrev Obj := InducedCategory C (forget P)

abbrev eval : Obj P ⥤ C := inducedFunctor (forget P)

def tag (X : C) (x : SumFrame L X) : Obj P := Sigma.mk X x

def layout (x : Obj P) : SumFrame L ((eval P).obj x) :=
  (show Σ X, SumFrame L X from x).2

instance essSurj : (eval P).EssSurj where
  mem_essImage X := ⟨tag P X (P.frame X),⟨Iso.refl X⟩⟩

instance tensorStruct : MonoidalCategoryStruct (Obj P) where
  tensorObj x y := tag P _ (SumFrame.tensor (layout P x) (layout P y))
  tensorUnit := tag P _ (P.frame (𝟙_ C))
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

end Presentations
end CatLib.Frobenius.FusionTree
