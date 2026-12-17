/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:16:21 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Finite
public import CatLib.TwoCategory.Structural.Connected.Morita
public import CatLib.TwoCategory.Reconstruction
public import CatLib.TwoCategory.Modules.Embedding

/-! # Reconstruction without global connectedness

The component comparison at `G` is a biequivalence as soon as separable
monads at `G` split. In the direction of essential surjectivity, the
splitting itself exhibits the desired object in the component. See
Décoppet, *Multifusion Categories and Finite Semisimple 2-Categories*,
§2.1, and Douglas–Reutter, §1.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Component
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,max v w} B] (k : Type t) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B] (G : B)

/-- Hom out of `G`, with postcomposition on 1-cells and whiskering on 2-cells. -/
def comparison : Pseudofunctor (Component G) (ModCat.{w,max v w} k (EndMonoidal G)) :=
  (inclusion G).toPseudofunctor.comp (Comparison.pseudofunctor G k)

/-- The comparison is locally an equivalence even without splittings. -/
instance (X Y : Component G) : ((comparison k G).mapFunctor X Y).IsEquivalence :=
  X.condenses.some.onHom k Y.obj

/-- Restriction of the comparison to the base object gives the regular module. -/
theorem comparison_base :
    letI := endMultifusion k G
    (comparison k G).obj (base G) = ModCat.regular k (EndMonoidal G) := rfl

/-- On base loops the comparison is right translation, including on 2-cells. -/
def comparisonEnd :
    letI := endMultifusion k G
    Gray.onEnd (comparison k G) (base G) ≅
      (ModCat.regularEnd k (EndMonoidal G)).functor := by
  letI := endMultifusion k G
  let F := Gray.onEnd (comparison k G) (base G)
  let H := (ModCat.regularEnd k (EndMonoidal G)).functor
  let s (f : EndMonoidal G) : F.obj f ≅ H.obj f := by
    let e : (F.obj f).obj.toFunctor ≅ (H.obj f).obj.toFunctor := Iso.refl _
    have h : IsModuleNatTrans (EndMonoidal G) e.hom := by
      intro X m
      change (α_ X m f).inv ≫ 𝟙 _ = X ◁ 𝟙 (m ≫ f) ≫ (α_ X m f).inv
      rw [whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk e h (IsModuleNatTrans.inv e h))
  refine NatIso.ofComponents s ?_
  intro f g η
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  refine funext fun (m : G ⟶ G) => ?_
  change m ◁ η ≫ 𝟙 _ = 𝟙 _ ≫ m ◁ η
  rw [Category.id_comp, Category.comp_id]

variable [IsAlgClosed k] [CharZero k]

/-- Only separable monads at the basepoint have to split in order
to realize every module over its endomorphism category. -/
def reconstructionOfSeparable
    (split : ∀ A : Mon (EndMonoidal G), IsSeparableAlgebraObject A.X →
      Nonempty (SeparableSplitting A.mon)) :
    Biequivalence (Component G) (ModCat.{w,max v w} k (EndMonoidal G)) where
  functor := comparison k G
  isBiequivalence := {
    onHom := fun _ _ => inferInstance
    onObjects := fun M => by
      let := endMultifusion k G
      obtain ⟨A, ha, ⟨e⟩⟩ := ModCat.exists_algebra_presentation k M
      obtain ⟨s⟩ := split A ha
      refine ⟨⟨s.target, ⟨s.adj.toCondensation⟩⟩, ⟨chain ?_ (reverse e)⟩⟩
      exact ModCat.ofModuleEquivalence (M := Comparison.obj G k s.target)
        (N := ModCat.ofAlgebra k A ha) (SeparableSplitting.moduleEquivalence (A := A) k s) }

/-- Reconstruction on the entire component, using the given splittings
of possibly nonunital 2-condensation monads in the ambient bicategory. -/
def reconstruction (split : IsCondensationComplete B) :
    Biequivalence (Component G) (ModCat.{w,max v w} k (EndMonoidal G)) :=
  reconstructionOfSeparable k G fun A => (split.separable_iff_splits A.X).mp

end CatLib.TwoCategory.Component
