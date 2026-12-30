/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:17:06 +08:00
-/
module

public import CatLib.TensorCategory.Module.AssemblyNaturality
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

@[simp] theorem componentMap_id (M : ModCat.{u,u+1} k C) :
    componentMap (Bicategory.Equivalence.id M) = Equiv.refl _ :=
  ModuleEquivalence.orbitEquiv_refl k M.exactAction

/-- Any composite equivalence acts on components by the composite bijection.
Only the forward leg of the composite needs to be specified up to isomorphism. -/
theorem componentMap_of_compIso {P : ModCat.{u,u+1} k C} (F : Bicategory.Equivalence N P)
    {H : Bicategory.Equivalence M P} (a : E.hom ≫ F.hom ≅ H.hom) :
    componentMap H = (componentMap E).trans (componentMap F) :=
  (ModuleEquivalence.orbitEquiv_congr k M.exactAction P.exactAction
    (E := toModuleEquivalence H)
    (F := (toModuleEquivalence E).trans (toModuleEquivalence F))
    (((rightExactModuleFunctor C M P k).ι ⋙ ModuleFunctor.forget).mapIso a.symm)).trans
      (ModuleEquivalence.orbitEquiv_trans k M.exactAction N.exactAction P.exactAction
        (toModuleEquivalence E) (toModuleEquivalence F))

/-- Every chosen inverse equivalence induces the inverse bijection. -/
theorem componentMap_of_inverse {F : Bicategory.Equivalence N M} (a : F.hom ≅ E.inv) :
    componentMap F = (componentMap E).symm := by
  have h := componentMap_of_compIso E F (H := Bicategory.Equivalence.id M)
    ((E.hom ◁ᵢ a) ≪≫ E.unit.symm)
  rw [componentMap_id] at h
  ext i
  obtain ⟨j, rfl⟩ := (componentMap E).surjective i
  exact (Equiv.congr_fun h.symm j).trans ((componentMap E).symm_apply_apply j).symm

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

/-- The projection squares commute with all 2-cells between equivalences
over the same bijection of components. -/
theorem projectionSquare_naturality (F : Bicategory.Equivalence M N)
    (u : componentMap E = componentMap F) (a : E.hom ⟶ F.hom) (i : ActionOrbit k M.exactAction) :
    OrbitSum.projection M i ◁ componentCellEquiv E F u a i ≫
      (projectionSquare F (i := i) rfl).hom =
    (projectionSquare E (Equiv.congr_fun u i)).hom ≫
      a ▷ OrbitSum.projection N (componentMap F i) :=
  mateEquiv_naturality (adjunction (OrbitSum.adj M i)) (adjunction (OrbitSum.adj N (componentMap F i)))
    (h := (inclusionSquare E (Equiv.congr_fun u i)).hom)
    (h' := (inclusionSquare F (i := i) rfl).hom)
    (componentCellEquiv E F u a i) a (inclusionSquare_naturality E F u a i)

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

section Over
variable {σ : ActionOrbit k M.exactAction ≃ ActionOrbit k N.exactAction}
    (w : componentMap E = σ)

/-- Apply the restricted equivalences to the coordinates in a fixed numbering
of source and target. -/
def onFamilyOver : Bicategory.Equivalence (sum (family M e))
    (sum (family N (e.trans σ))) :=
  ofModuleEquivalence (ModuleEquivalence.piCongr
    (M := fun i => (family M e i).carrier)
    (N := fun i => (family N (e.trans σ) i).carrier)
    (fun i => toModuleEquivalence (componentEquivalence E (Equiv.congr_fun w (e i)))))

/-- Summing the restricted equivalences intertwines the two assembly maps. -/
def assembleSquareOver :
    (onFamilyOver E e w).hom ≫ assemble N (e.trans σ) ≅ assemble M e ≫ E.hom := by
  let d := (actionComponent.directSum k M.exactAction).reindex e
  let d' := (actionComponent.directSum k N.exactAction).reindex (e.trans σ)
  let A : d.Equivalences d' :=
    fun i => toModuleEquivalence (componentEquivalence E (Equiv.congr_fun w (e i)))
  apply ObjectProperty.isoMk
  exact d.assemblyIso d' A (toModuleEquivalence E) fun i =>
    (toModuleEquivalence E).componentInclusion k M.exactAction N.exactAction
      (o := e i) (Equiv.congr_fun w (e i))

/-- The corresponding comparison for the tuple of right adjoint projections. -/
def splitSquareOver :
    split M e ≫ (onFamilyOver E e w).hom ≅ E.hom ≫ split N (e.trans σ) :=
  (splitComparison M e ▷ᵢ (onFamilyOver E e w).hom) ≪≫
    (equivalence M e).adj.rightIsoOfSquare (equivalence N (e.trans σ)).adj
      (onFamilyOver E e w) E (assembleSquareOver E e w) ≪≫
    (E.hom ◁ᵢ (splitComparison N (e.trans σ)).symm)

end Over

/-- Use the numbering induced by the equivalence itself. -/
abbrev onFamily := onFamilyOver E e rfl

/-- The assembly comparison in the induced numbering. -/
abbrev assembleSquare := assembleSquareOver E e rfl

/-- The splitting comparison in the induced numbering. -/
abbrev splitSquare := splitSquareOver E e rfl

variable (F : Bicategory.Equivalence M N) (u : componentMap E = componentMap F)
    (a : E.hom ⟶ F.hom)

/-- The product of the component restrictions of a 2-cell. -/
def onFamilyCell :
    (onFamilyOver E e u).hom ⟶ (onFamily F e).hom :=
  ObjectProperty.homMk ((ModuleFunctor.piFunctor C
    (fun i => (family M e i).carrier)
    (fun i => (family N (e.trans (componentMap F)) i).carrier)).map
      (fun i => (componentCellEquiv E F u a (e i)).hom))

/-- Assembly intertwines a 2-cell with the product of its restrictions. -/
theorem assembleSquare_naturality :
    onFamilyCell E e F u a ▷ assemble N (e.trans (componentMap F)) ≫
      (assembleSquare F e).hom =
    (assembleSquareOver E e u).hom ≫ assemble M e ◁ a := by
  let d := (actionComponent.directSum k M.exactAction).reindex e
  let d' := (actionComponent.directSum k N.exactAction).reindex (e.trans (componentMap F))
  let A : d.Equivalences d' :=
    fun i => toModuleEquivalence (componentEquivalence E (Equiv.congr_fun u (e i)))
  let B : d.Equivalences d' :=
    fun i => toModuleEquivalence (componentEquivalence F (i := e i) rfl)
  apply ObjectProperty.hom_ext
  apply d.assemblyIso_naturality d' A B (toModuleEquivalence E) (toModuleEquivalence F)
    (fun i => (toModuleEquivalence E).componentInclusion k M.exactAction N.exactAction
      (o := e i) (Equiv.congr_fun u (e i)))
    (fun i => (toModuleEquivalence F).componentInclusion k M.exactAction N.exactAction
      (o := e i) rfl) a.hom (fun i => (componentCellEquiv E F u a (e i)).hom)
  intro i x
  exact congrArg (fun z => z.hom.hom.app x) (inclusionSquare_naturality E F u a (e i))

/-- Splitting intertwines a 2-cell with the product of its restrictions. -/
theorem splitSquare_naturality :
    split M e ◁ onFamilyCell E e F u a ≫ (splitSquare F e).hom =
    (splitSquareOver E e u).hom ≫ a ▷ split N (e.trans (componentMap F)) := by
  let U := onFamilyOver E e u
  let V := onFamily F e
  let L := equivalence M e
  let R := equivalence N (e.trans (componentMap F))
  let g := onFamilyCell E e F u a
  let p := splitComparison M e
  let q := splitComparison N (e.trans (componentMap F))
  let h := (assembleSquareOver E e u).hom
  let h' := (assembleSquare F e).hom
  have sq := mateEquiv_naturality L.adj R.adj (h := h) (h' := h') g a
    (assembleSquare_naturality E e F u a)
  change split M e ◁ g ≫ (p.hom ▷ V.hom ≫ mateEquiv L.adj R.adj h' ≫ F.hom ◁ q.inv) =
    (p.hom ▷ U.hom ≫ mateEquiv L.adj R.adj h ≫ E.hom ◁ q.inv) ≫
      a ▷ split N (e.trans (componentMap F))
  rw [whisker_exchange_assoc, ← Category.assoc (L.inv ◁ g), sq, Category.assoc,
    ← whisker_exchange, Category.assoc, Category.assoc]

end OrbitSum
end CatLib.TwoCategory.ModCat
