/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:34:34 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Category
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Presenting a fusion category on graded spaces

A presentation identifies the tensor product on a split fusion category with the
sum over channels prescribed by `N : Rules I M`. Its tensor comparison transports
the associator and both unitors to graded spaces. This leaves `N.tensorHom` unchanged,
so the pentagon can be evaluated on individual channels.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, sections 4.9–4.10.
-/

@[expose] public section

universe z
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionMultiplicity.Rules

variable {I : Type z} {M : Type} [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I]

/-- A linear equivalence `F : GradedVec k I ≌ C`, with comparisons for the
unit and the binary tensor product. The coherence maps on graded spaces will
be recovered from those of `C`. -/
structure Presentation (N : Rules I M) (k : Type z) [Field k] (C : Type*) [Category.{z} C]
    [FusionCategory k C] where
  /-- The equivalence `F` from graded spaces to the given category. -/
  equivalence : GradedVec k I ≌ C
  /-- Scalar compatibility `P.equivalence.functor.map (r • f) = r • P.equivalence.functor.map f`. -/
  linear : equivalence.functor.Linear k
  /-- The distinguished line represents `𝟙_ C`. -/
  unitIso : 𝟙_ C ≅ equivalence.functor.obj (N.tensorUnit k)
  /-- The comparison `F X ⊗ F Y ≅ F (N.tensor X Y)`. -/
  tensorIso (X Y : GradedVec k I) :
    equivalence.functor.obj X ⊗ equivalence.functor.obj Y ≅ equivalence.functor.obj (N.tensor X Y)
  /-- The comparison intertwines `P.equivalence.functor.map f ⊗ₘ P.equivalence.functor.map g` with `P.equivalence.functor.map (N.tensorHom f g)`. -/
  naturality {X X' Y Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') :
    (equivalence.functor.map f ⊗ₘ equivalence.functor.map g) ≫ (tensorIso X' Y').hom =
      (tensorIso X Y).hom ≫ equivalence.functor.map (N.tensorHom f g)

namespace Presentation

variable {N : Rules I M} {k : Type z} [Field k] {C : Type*} [Category.{z} C] [FusionCategory k C]
  (P : N.Presentation k C)

/-- Conjugate `α_ (P.equivalence.functor.obj X) (P.equivalence.functor.obj Y) (P.equivalence.functor.obj Z)` by the two iterated comparisons. -/
def associator (X Y Z : GradedVec k I) : N.tensor (N.tensor X Y) Z ≅ N.tensor X (N.tensor Y Z) :=
  P.equivalence.functor.preimageIso ((P.tensorIso (N.tensor X Y) Z).symm ≪≫
    ((P.tensorIso X Y).symm ⊗ᵢ Iso.refl _) ≪≫ α_ (P.equivalence.functor.obj X) (P.equivalence.functor.obj Y) (P.equivalence.functor.obj Z) ≪≫
    (Iso.refl _ ⊗ᵢ P.tensorIso Y Z) ≪≫ P.tensorIso X (N.tensor Y Z))

/-- The left constraint `N.tensor (N.tensorUnit k) X ≅ X` induced by `λ_ (P.equivalence.functor.obj X)`. -/
def leftUnitor (X : GradedVec k I) : N.tensor (N.tensorUnit k) X ≅ X :=
  P.equivalence.functor.preimageIso ((P.tensorIso (N.tensorUnit k) X).symm ≪≫ (P.unitIso.symm ⊗ᵢ Iso.refl _) ≪≫
    λ_ (P.equivalence.functor.obj X))

/-- The right constraint `N.tensor X (N.tensorUnit k) ≅ X` induced by `ρ_ (P.equivalence.functor.obj X)`. -/
def rightUnitor (X : GradedVec k I) : N.tensor X (N.tensorUnit k) ≅ X :=
  P.equivalence.functor.preimageIso ((P.tensorIso X (N.tensorUnit k)).symm ≪≫ (Iso.refl _ ⊗ᵢ P.unitIso.symm) ≪≫
    ρ_ (P.equivalence.functor.obj X))

/-- The channel tensor product with transported constraints and whiskering by
`N.tensorHom (𝟙 X) g` and `N.tensorHom f (𝟙 Y)`. -/
@[instance_reducible] def categoryStruct : MonoidalCategoryStruct (GradedVec k I) where
  tensorObj := N.tensor
  whiskerLeft X _ _ g := N.tensorHom (𝟙 X) g
  whiskerRight f Y := N.tensorHom f (𝟙 Y)
  tensorHom := N.tensorHom
  tensorUnit := N.tensorUnit k
  associator := P.associator
  leftUnitor := P.leftUnitor
  rightUnitor := P.rightUnitor

set_option backward.isDefEq.respectTransparency false in
/-- The comparison isomorphisms induce the specified structure along `F`. -/
def inducingData :
    letI := P.categoryStruct
    Monoidal.InducingFunctorData P.equivalence.functor := by
  have hL (X : GradedVec k I) {Y Z : GradedVec k I} (g : Y ⟶ Z) :
      P.equivalence.functor.obj X ◁ P.equivalence.functor.map g ≫ (P.tensorIso X Z).hom =
        (P.tensorIso X Y).hom ≫ P.equivalence.functor.map (N.tensorHom (𝟙 X) g) := by
    have h := P.naturality (𝟙 X) g
    rw [P.equivalence.functor.map_id, id_tensorHom] at h
    exact h
  have hR {X Y : GradedVec k I} (f : X ⟶ Y) (Z : GradedVec k I) :
      P.equivalence.functor.map f ▷ P.equivalence.functor.obj Z ≫ (P.tensorIso Y Z).hom =
        (P.tensorIso X Z).hom ≫ P.equivalence.functor.map (N.tensorHom f (𝟙 Z)) := by
    have h := P.naturality f (𝟙 Z)
    rw [P.equivalence.functor.map_id, MonoidalCategory.tensorHom_id] at h
    exact h
  letI := P.categoryStruct
  refine {
    μIso := P.tensorIso
    εIso := P.unitIso
    whiskerLeft_eq := fun X {_ _} f => ((Iso.inv_comp_eq _).mpr (hL X f)).symm
    whiskerRight_eq := fun f Y => ((Iso.inv_comp_eq _).mpr (hR f Y)).symm
    tensorHom_eq := fun f g => ((Iso.inv_comp_eq _).mpr (P.naturality f g)).symm
    associator_eq := fun X Y Z => ?_
    leftUnitor_eq := fun X => ?_
    rightUnitor_eq := fun X => ?_ }
  all_goals
    change P.equivalence.functor.map (P.equivalence.functor.preimage _) = _
    simp
    rfl

/-- The monoidal structure on `GradedVec k I` with the original `N.tensor` and `N.tensorHom`. -/
@[instance_reducible] def monoidalCategory : MonoidalCategory (GradedVec k I) :=
  letI := P.categoryStruct
  Monoidal.induced P.equivalence.functor P.inducingData

/-- The equivalence functor is strong monoidal with comparisons `P.unitIso` and `P.tensorIso`. -/
@[instance_reducible] def monoidalFunctor :
    letI := P.monoidalCategory
    P.equivalence.functor.Monoidal :=
  letI := P.categoryStruct
  Monoidal.fromInducedMonoidal P.equivalence.functor P.inducingData

/-- Naturality of the transported associator for the explicit `N.tensorHom`. -/
theorem associator_naturality {X X' Y Y' Z Z' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    N.tensorHom (N.tensorHom f g) h ≫ (P.associator X' Y' Z').hom =
      (P.associator X Y Z).hom ≫ N.tensorHom f (N.tensorHom g h) :=
  P.monoidalCategory.associator_naturality f g h

/-- The pentagon on `W, X, Y, Z` in channel coordinates. -/
theorem pentagon (W X Y Z : GradedVec k I) :
    N.tensorHom (P.associator W X Y).hom (𝟙 Z) ≫ (P.associator W (N.tensor X Y) Z).hom ≫
      N.tensorHom (𝟙 W) (P.associator X Y Z).hom =
        (P.associator (N.tensor W X) Y Z).hom ≫ (P.associator W X (N.tensor Y Z)).hom :=
  P.monoidalCategory.pentagon W X Y Z

/-- The triangle with the distinguished line `N.tensorUnit k`. -/
theorem triangle (X Y : GradedVec k I) :
    (P.associator X (N.tensorUnit k) Y).hom ≫ N.tensorHom (𝟙 X) (P.leftUnitor Y).hom =
      N.tensorHom (P.rightUnitor X).hom (𝟙 Y) :=
  P.monoidalCategory.triangle X Y

end Presentation
end CatLib.FusionMultiplicity.Rules
