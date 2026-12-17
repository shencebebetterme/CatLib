/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:06:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaColumn
public import CatLib.TensorCategory.Module.Precomposition
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! # Projection onto a multitensor column (EGNO 7.17.5)

The column is coreflective. Because the inclusion is fully faithful,
precomposing module functors with the projection is fully faithful too.
This reduces the determination of a map between column functors to the
regular module category.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open RightExactModuleFunctor
open scoped CatLib.SerreSubcategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section General

variable {k : Type*} [Field k] {C M : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    (N : Type*) [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    (P : RightExactModuleFunctor C C M k) {I : M ⥤ C}
    (d : I ⊣ P.obj.toFunctor) [I.Full] [I.Faithful]

/-- Restriction along a coreflector is fully faithful on module transformations. -/
def precomposeFullyFaithful : (precompose N P).FullyFaithful := by
  let : P.obj.toFunctor.EssSurj := ⟨fun m =>
    ⟨I.obj m, ⟨(asIso (d.unit.app m)).symm⟩⟩⟩
  let e := d.whiskerLeft N
  let (H : M ⥤ N) (m : M) : IsIso ((e.unit.app H).app m) := by
    simp only [e, Adjunction.whiskerLeft_unit_app_app]
    infer_instance
  let (H : M ⥤ N) : IsIso (e.unit.app H) := NatIso.isIso_of_isIso_app _
  let : IsIso e.unit := NatIso.isIso_of_isIso_app _
  let w := e.fullyFaithfulLOfIsIsoUnit
  exact {
    preimage := fun {F G} a => ObjectProperty.homMk (show F.obj ⟶ G.obj from {
      hom := w.preimage a.hom.hom
      comm := ModuleFunctor.equivariant_of_whiskerLeft P.obj _ (by
        change IsModuleNatTrans C (F := (P.obj.comp F.obj).toFunctor)
          (G := (P.obj.comp G.obj).toFunctor)
          (((Functor.whiskeringLeft C M N).obj P.obj.toFunctor).map (w.preimage a.hom.hom))
        rw [w.map_preimage]
        exact a.hom.comm) })
    map_preimage := fun a => ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (w.map_preimage a.hom.hom))
    preimage_map := fun a => ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (w.preimage_map a.hom.hom)) }

end General

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {U : C} (u : Retract U (𝟙_ C))

/-- The inclusion `X ⊗ U → X` is natural in `X`. -/
def projectCounit : (project k u).obj.toFunctor ⋙ (column u).ι ⟶ 𝟭 C where
  app X := X ◁ u.i ≫ (ρ_ X).hom
  naturality X Y f := by
    change f ▷ U ≫ Y ◁ u.i ≫ (ρ_ Y).hom = (X ◁ u.i ≫ (ρ_ X).hom) ≫ f
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

instance projectCounit_mono (X : C) : Mono ((projectCounit k u).app X) := by
  let : Mono (X ◁ u.i) := inferInstanceAs (Mono (u.map (tensorLeft X)).i)
  exact mono_comp (X ◁ u.i) (ρ_ X).hom

/-- The column inclusion is left adjoint to projection. Naturality and
monicity of the counit give the second triangle identity. -/
def projectAdjunction : (column u).ι ⊣ (project k u).obj.toFunctor where
  unit := {
    app X := (column u).homMk (columnIso u X).inv
    naturality X Y f := by
      apply (column u).hom_ext
      change f.hom ≫ (columnIso u Y).inv =
        (columnIso u X).inv ≫ f.hom ▷ U
      apply (cancel_mono (columnIso u Y).hom).mp
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      exact (show (columnIso u X).inv ≫ f.hom ▷ U ≫ (columnIso u Y).hom = f.hom from by
        rw [show f.hom ▷ U ≫ (columnIso u Y).hom = (columnIso u X).hom ≫ f.hom from
          (projectCounit k u).naturality f.hom, Iso.inv_hom_id_assoc]).symm }
  counit := projectCounit k u
  left_triangle_components X := (columnIso u X).inv_hom_id
  right_triangle_components X := by
    let Y := (project k u).obj.toFunctor.obj X
    apply (column u).hom_ext
    change (columnIso u Y).inv ≫ (projectCounit k u).app X ▷ U = 𝟙 _
    have e : (projectCounit k u).app X ▷ U = (columnIso u Y).hom :=
      (cancel_mono ((projectCounit k u).app X)).mp
        ((projectCounit k u).naturality ((projectCounit k u).app X))
    rw [e, Iso.inv_hom_id]

end CatLib.BlockMorita
