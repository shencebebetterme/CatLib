/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:45:03 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.Holonomy
public import CatLib.TwoCategory.Local.TwoVect.Transport

/-! # Comparison of local modules and braided module categories

The underlying biequivalence in Décoppet–Xu, Proposition 3.1.3, in
the pure tensor presentation of 2Vect. To internalize a braided
category of modules, transport the action to the Deligne product, pull
the braiding back along the comparison equivalence and extend it to
the unique holonomy 2-cell. This file concerns the bicategories
before adding relative tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v u w t

namespace BraidedModCat
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {M N P : BraidedModCat.{v,u} k C}

/-- A module functor is braided if it is module-isomorphic to a braided functor. -/
theorem preserves_of_iso {F G : M.base ⟶ N.base} (i : F ≅ G)
    (h : preserves M N G) : preserves M N F := by
  intro X m
  let e : F.obj.toFunctor ≅ G.obj.toFunctor :=
    ((rightExactModuleFunctor C M.base N.base k).ι ⋙ ModuleFunctor.forget).mapIso i
  have n : X ⊴ₗ e.hom.app m ≫ N.σ X (G.obj.toFunctor.obj m) =
      N.σ X (F.obj.toFunctor.obj m) ≫ X ⊴ₗ e.hom.app m := by
    have a := N.braiding.val.hom.naturality (𝟙 X ×ₘ e.hom.app m)
    change (𝟙 X ⊵ₗ _ ≫ X ⊴ₗ e.hom.app m) ≫ _ = _ ≫ 𝟙 X ⊵ₗ _ ≫ X ⊴ₗ e.hom.app m at a
    erw [id_actionHomLeft, Category.id_comp] at a
    exact a
  have c (Y : C) (y : M.base) : μₗ F.obj.toFunctor Y y ≫ e.hom.app (Y ⊙ₗ y) =
      Y ⊴ₗ e.hom.app y ≫ μₗ G.obj.toFunctor Y y := i.hom.hom.comm Y y
  apply (cancel_mono (e.hom.app (X ⊙ₗ m))).mp
  rw [Category.assoc, c, ← Category.assoc, ← n, Category.assoc, h X m,
    Category.assoc, e.hom.naturality, ← Category.assoc (μₗ F.obj.toFunctor X m), c,
    Category.assoc]

/-- Cancel a faithful braided functor on the target side. -/
theorem preserves_cancel {F : M.base ⟶ N.base} {G : N.base ⟶ P.base}
    [G.obj.toFunctor.Faithful] (g : preserves N P G) (h : preserves M P (F ≫ G)) :
    preserves M N F := by
  intro X m
  apply G.obj.toFunctor.map_injective
  apply (cancel_epi (μₗ G.obj.toFunctor X (F.obj.toFunctor.obj m))).mp
  rw [G.obj.toFunctor.map_comp, G.obj.toFunctor.map_comp, ← Category.assoc, ← g X,
    Category.assoc, ← Category.assoc (μₗ G.obj.toFunctor _ _)]
  exact h X m

/-- An equivalence whose forward arrow preserves the braiding lifts
to the bicategory of braided modules. -/
def liftEquivalence (e : Bicategory.Equivalence M.base N.base) (h : preserves M N e.hom) :
    Bicategory.Equivalence M N := by
  letI : e.hom.obj.toFunctor.Faithful :=
    inferInstanceAs (ModCat.toModuleEquivalence e).toFunctor.Faithful
  have q : preserves N M e.inv :=
    preserves_cancel h (preserves_of_iso e.counit (preserves_id N))
  exact Bicategory.Equivalence.mkOfAdjointifyCounit (f := (⟨e.hom,h⟩ : M ⟶ N))
    (g := (⟨e.inv,q⟩ : N ⟶ M)) (ObjectProperty.isoMk _ e.unit) (ObjectProperty.isoMk _ e.counit)

end BraidedModCat

variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]

namespace LocalModule

variable (N : BraidedModCat.{u,u+1} k A.carrier)

/-- Pull back the given module braiding through the ordinary comparison
equivalence of the external action with the original action. -/
def transported :
    ModuleBraiding A.carrier (InternalModule.internalize N.base).external.carrier :=
  let E := InternalModule.comparisonEquivalence N.base
  let ff := Functor.FullyFaithful.ofFullyFaithful E.toFunctor
  ⟨ActionIso.pullback ff N.braiding.val, ActionIso.pullback_laws ff N.braiding.val N.braiding.property⟩

/-- Construct the internal action and global holonomy from a braided
module category by the two Deligne extensions. -/
def internalize : LocalModule A :=
  ⟨InternalModule.internalize N.base,
    (InternalModule.internalize N.base).holonomyEquiv.symm (transported N)⟩

/-- The extension and restriction comparison preserves the braiding. -/
theorem comparison_preserves :
    BraidedModCat.preserves (internalize N).external N
      (InternalModule.externalInternalize N.base).hom := by
  intro X m
  let P := InternalModule.internalize N.base
  let E := InternalModule.comparisonEquivalence N.base
  let ff := Functor.FullyFaithful.ofFullyFaithful E.toFunctor
  change N.braiding.val.hom.app (X,E.toFunctor.obj m) ≫ μₗ E.toFunctor X m =
    μₗ E.toFunctor X m ≫ E.toFunctor.map
      ((P.holonomyEquiv (P.holonomyEquiv.symm (transported N))).val.hom.app (X,m))
  rw [Equiv.apply_symm_apply]
  exact (ActionIso.pullback_app ff N.braiding.val X m).symm

/-- The round trip is an equivalence of braided module categories. -/
def externalInternalize : Bicategory.Equivalence (internalize N).external N :=
  BraidedModCat.liftEquivalence (InternalModule.externalInternalize N.base)
    (comparison_preserves N)

/-- Full comparison on the underlying bicategories of local modules. -/
def biequivalence (A : TwoVect.{u,u+1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] :
    Biequivalence (LocalModule A) (BraidedModCat.{u,u+1} k A.carrier) where
  functor := (restrict A).toPseudofunctor
  isBiequivalence := {
    onHom M N := inferInstanceAs (𝟭 (M.external ⟶ N.external)).IsEquivalence
    onObjects N := ⟨internalize N, ⟨externalInternalize N⟩⟩ }

end LocalModule

/-- The comparison for the monoidal product and braiding induced by
an actual algebra object of 2Vect with a chosen braided structure. -/
def AlgebraObject.localBiequivalence (R : AlgebraObject k) (b : R.Braiding) :
    letI := R.braidingEquiv b
    Biequivalence (R.LocalModules b) (BraidedModCat.{u,u+1} k R.toMonoidal.base.carrier) :=
  letI := R.braidingEquiv b
  LocalModule.biequivalence R.toMonoidal.base

end CatLib.TwoCategory.TwoVect
