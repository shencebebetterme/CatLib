/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:17:06 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitRestriction
public import CatLib.TwoCategory.AdjointSquare
public import CatLib.TwoCategory.Modules.Decomposition

/-! # Naturality of the decomposition in the bicategory of modules

A bicategorical equivalence acts on the indecomposable components of the
source. Each resulting square of inclusions commutes up to an invertible
module transformation. Taking right adjoints also gives the square of
projections. The same holds for the full assembly and splitting maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe u t
variable {k : Type u} [Field k] {C : Type t} [Category.{u} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [EnoughProjectives C]
    {M N : ModCat.{u,u+1} k C} (E : Bicategory.Equivalence M N)

/-- The bijection of summands of two equivalent modules. -/
def componentMap : ActionOrbit k M.exactAction ≃ ActionOrbit k N.exactAction :=
  (toModuleEquivalence E).orbitEquiv k M.exactAction N.exactAction

/-- Isomorphic 1-cells induce the same matching of summands. -/
theorem componentMap_congr {E F : Bicategory.Equivalence M N} (a : E.hom ≅ F.hom) :
    componentMap E = componentMap F :=
  ModuleEquivalence.orbitEquiv_congr k M.exactAction N.exactAction
    (E := toModuleEquivalence E) (F := toModuleEquivalence F)
    (((rightExactModuleFunctor C M N k).ι ⋙ ModuleFunctor.forget).mapIso a)

variable {i : ActionOrbit k M.exactAction} {j : ActionOrbit k N.exactAction}
    (w : componentMap E i = j)

/-- Restriction is itself an equivalence in the bicategory. -/
def componentEquivalence : Bicategory.Equivalence (M.component i) (N.component j) :=
  ofModuleEquivalence
    ((toModuleEquivalence E).componentEquivalence k M.exactAction N.exactAction w)

/-- Transporting a component and then including agrees with including first. -/
def inclusionSquare :
    (componentEquivalence E w).hom ≫ N.componentInclusion j ≅ M.componentInclusion i ≫ E.hom :=
  ObjectProperty.isoMk _
    ((toModuleEquivalence E).componentInclusion k M.exactAction N.exactAction w)

/-- The right adjoints defining the orbit projections are equivariantly natural. -/
def projectionSquare :
    OrbitSum.projection M i ≫ (componentEquivalence E w).hom ≅ E.hom ≫ OrbitSum.projection N j :=
  (adjunction (OrbitSum.adj M i)).rightIsoOfSquare (adjunction (OrbitSum.adj N j))
    (componentEquivalence E w) E (inclusionSquare E w)

/-- Any matching and family of equivalences between the matched components
assemble to a bicategorical equivalence. -/
def ofComponents (e : ActionOrbit k M.exactAction ≃ ActionOrbit k N.exactAction)
    (A : ∀ i, Bicategory.Equivalence (M.component i) (N.component (e i))) :
    Bicategory.Equivalence M N := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := M.carrier)
  exact ofModuleEquivalence
    (ModuleEquivalence.glueComponents k M.exactAction N.exactAction e (fun i => toModuleEquivalence (A i)))

@[simp] theorem componentMap_ofComponents
    (e : ActionOrbit k M.exactAction ≃ ActionOrbit k N.exactAction)
    (A : ∀ i, Bicategory.Equivalence (M.component i) (N.component (e i))) :
    componentMap (ofComponents e A) = e := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M.carrier)
  exact ModuleEquivalence.orbitEquiv_glueComponents k M.exactAction N.exactAction e
    (fun i => toModuleEquivalence (A i))

/-- An equivalence exists precisely when the summands can be paired by equivalences. -/
theorem equivalent_iff_components (M N : ModCat.{u,u+1} k C) :
    Nonempty (Bicategory.Equivalence M N) ↔
      ∃ e : ActionOrbit k M.exactAction ≃ ActionOrbit k N.exactAction,
        ∀ i, Nonempty (Bicategory.Equivalence (M.component i) (N.component (e i))) := by
  constructor
  · rintro ⟨E⟩
    exact ⟨componentMap E, fun i => ⟨componentEquivalence E (i := i) rfl⟩⟩
  · rintro ⟨e, A⟩
    exact ⟨ofComponents e (fun i => (A i).some)⟩

/-- Arbitrary 2-cells correspond to their restrictions on matching components. -/
def componentCellEquiv (F : Bicategory.Equivalence M N) (u : componentMap E = componentMap F) :
    (E.hom ⟶ F.hom) ≃ ∀ i,
      (componentEquivalence E (Equiv.congr_fun u i)).hom ⟶
        (componentEquivalence F (i := i) rfl).hom := by
  let X := fun i => (componentEquivalence E (Equiv.congr_fun u i)).hom
  let Y := fun i => (componentEquivalence F (i := i) rfl).hom
  let A := (rightExactModuleFunctor C M N k).fullyFaithfulι
  exact (A.homEquiv (X := E.hom) (Y := F.hom)).trans <|
    (ModuleEquivalence.componentHomEquiv k M.exactAction N.exactAction
      (componentMap F) (toModuleEquivalence E) (toModuleEquivalence F) u rfl).trans <|
    Equiv.piCongrRight fun i =>
      ((rightExactModuleFunctor C (M.component i) (N.component (componentMap F i)) k).fullyFaithfulι.homEquiv
        (X := X i) (Y := Y i)).symm

/-- The inclusion squares commute with equivariant 2-cells, even noninvertible ones. -/
theorem inclusionSquare_naturality (F : Bicategory.Equivalence M N)
    (u : componentMap E = componentMap F) (a : E.hom ⟶ F.hom) (i : ActionOrbit k M.exactAction) :
    (componentCellEquiv E F u a i ▷ N.componentInclusion (componentMap F i)) ≫
      (inclusionSquare F (i := i) rfl).hom =
    (inclusionSquare E (Equiv.congr_fun u i)).hom ≫ (M.componentInclusion i ◁ a) := by
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext x
  let y : (actionComponent k M.exactAction i).FullSubcategory := x
  change a.hom.hom.app y.obj ≫ 𝟙 _ = 𝟙 _ ≫ a.hom.hom.app y.obj
  rw [Category.id_comp, Category.comp_id]

/-- Invertible 2-cells can be detected and glued on the paired components. -/
theorem iso_iff_components (F : Bicategory.Equivalence M N) :
    Nonempty (E.hom ≅ F.hom) ↔
      ∃ u : componentMap E = componentMap F, ∀ i,
        Nonempty ((componentEquivalence E (Equiv.congr_fun u i)).hom ≅
          (componentEquivalence F (i := i) rfl).hom) := by
  have m := ModuleEquivalence.iso_iff_components k M.exactAction N.exactAction
    (toModuleEquivalence E) (toModuleEquivalence F)
  constructor
  · rintro ⟨a⟩
    obtain ⟨u, b⟩ := m.mp ⟨(rightExactModuleFunctor C M N k).ι.mapIso a⟩
    exact ⟨u, fun i => ⟨ObjectProperty.isoMk _ (b i).some⟩⟩
  · rintro ⟨u, b⟩
    obtain ⟨a⟩ := m.mpr ⟨u, fun i =>
      ⟨(rightExactModuleFunctor C (M.component i) (N.component (componentMap F i)) k).ι.mapIso
        (b i).some⟩⟩
    exact ⟨ObjectProperty.isoMk _ a⟩

namespace OrbitSum
variable {I : Type} [Finite I] (e : I ≃ ActionOrbit k M.exactAction)

/-- Apply the restricted equivalences to the corresponding coordinates in the sum. -/
def onFamily : Bicategory.Equivalence (sum (family M e))
    (sum (family N (e.trans (componentMap E)))) :=
  ofModuleEquivalence (ModuleEquivalence.piCongr
    (M := fun i => (family M e i).carrier)
    (N := fun i => (family N (e.trans (componentMap E)) i).carrier)
    (fun i => toModuleEquivalence (componentEquivalence E (i := e i) rfl)))

/-- Summing the restricted equivalences intertwines the two assembly maps. -/
def assembleSquare :
    (onFamily E e).hom ≫ assemble N (e.trans (componentMap E)) ≅ assemble M e ≫ E.hom := by
  let d := (actionComponent.directSum k M.exactAction).reindex e
  let d' := (actionComponent.directSum k N.exactAction).reindex (e.trans (componentMap E))
  let A : d.Equivalences d' :=
    fun i => toModuleEquivalence (componentEquivalence E (i := e i) rfl)
  apply ObjectProperty.isoMk
  exact d.assemblyIso d' A (toModuleEquivalence E) fun i =>
    (toModuleEquivalence E).componentInclusion k M.exactAction N.exactAction (o := e i) rfl

/-- The same square commutes for the tuples of right adjoint projections. -/
def splitSquare :
    split M e ≫ (onFamily E e).hom ≅ E.hom ≫ split N (e.trans (componentMap E)) :=
  (splitComparison M e ▷ᵢ (onFamily E e).hom) ≪≫
    (equivalence M e).adj.rightIsoOfSquare (equivalence N (e.trans (componentMap E))).adj
      (onFamily E e) E (assembleSquare E e) ≪≫
    (E.hom ◁ᵢ (splitComparison N (e.trans (componentMap E))).symm)

end OrbitSum
end CatLib.TwoCategory.ModCat
