/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:06:42 +08:00
-/
module

public import CatLib.FusionCategory.ModuleProduct
public import CatLib.TwoCategory.Modules.Sums
public import CatLib.TwoCategory.Modules.Presentation
public import CatLib.TensorCategory.Module.DualProjectors
public import CatLib.TensorCategory.Module.SummandComparison

/-! # Decomposition of a finite semisimple module category

The components of an exact module are its action orbits on simple
objects (EGNO §§7.6 and 7.12). We promote the internal decomposition to
a direct sum in the bicategory of module categories. The internal
sum equivalence supplies assembly. Uniqueness of right adjoints
identifies its inverse with the tuple of right adjoints of the
component inclusions. Only simplicity requires a finite multitensor
base over an algebraically closed field.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u t

variable {k : Type u} [Field k] {C : Type t} [Category.{u} C]

section Components
variable [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [EnoughProjectives C] (M : ModCat.{u,u+1} k C)

/-- The module category supported on a single action orbit. -/
def component (o : ActionOrbit k M.exactAction) : ModCat.{u,u+1} k C := by
  let P := actionComponent k M.exactAction o
  have e := actionComponent.finiteSemisimple k M.exactAction o M.semisimple
  letI := e.1
  letI := fullSubcategoryAction P (actionComponent.stable k M.exactAction o)
  letI := actionComponent.linearModuleCategory k M.exactAction o
  exact of k C P.FullSubcategory e.2

/-- Its full inclusion intertwines the actions by the identity lineator. -/
def componentInclusion (o : ActionOrbit k M.exactAction) : component M o ⟶ M :=
  ⟨fullSubcategoryModuleInclusion _ (actionComponent.stable k M.exactAction o),
    inferInstanceAs (PreservesFiniteColimits (actionComponent k M.exactAction o).ι),
    inferInstanceAs ((actionComponent k M.exactAction o).ι.Linear k)⟩

namespace OrbitSum
open Bicategory

/-- The right adjoint of the inclusion retains the component at an orbit. -/
def projection (o : ActionOrbit k M.exactAction) : M ⟶ M.component o :=
  (RightExactModuleFunctor.rightAdjointData (M.componentInclusion o) M.exactAction).1

def adj (o : ActionOrbit k M.exactAction) :
    RightExactModuleFunctor.AdjunctionData (M.componentInclusion o) (projection M o) :=
  (RightExactModuleFunctor.rightAdjointData (M.componentInclusion o) M.exactAction).2

variable {ι : Type} (e : ι ≃ ActionOrbit k M.exactAction)

/-- The family of component categories in the selected numbering. -/
def family (i : ι) := M.component (e i)

variable [Finite ι]

/-- Assemble all the projections into a single module functor. -/
def split : M ⟶ sum (family M e) :=
  tupleHom (family M e) fun i => projection M (e i)

/-- Assembly as a module equivalence with the chosen indexing of the orbits. -/
def assembly : ModuleEquivalence C (sum (family M e)) M :=
  ((actionComponent.directSum k M.exactAction).reindex e).equivalence

/-- The internal module decomposition gives an equivalence of the bundled modules. -/
def equivalence : Bicategory.Equivalence (sum (family M e)) M :=
  ofModuleEquivalence (assembly M e)

/-- Take the biproduct of the objects in their ambient module category. -/
def assemble : sum (family M e) ⟶ M := (equivalence M e).hom

instance assemble_isEquivalence : (assemble M e).obj.toFunctor.IsEquivalence :=
  (assembly M e).isEquivalence

/-- Restricting assembly to a single summand recovers its full inclusion. -/
def restriction (i : ι) :
    inclusion (family M e) i ≫ assemble M e ≅ M.componentInclusion (e i) := by
  let d := (actionComponent.directSum k M.exactAction).reindex e
  let F := inclusion (family M e) i
  let U := M.componentInclusion (e i)
  let a : (F ≫ ModCat.projection (family M e) i) ≫ U ≅ F ≫ assemble M e := by
    apply ObjectProperty.isoMk
    refine d.summandIso i F.obj ?_
    intro x j ne
    let V := F ≫ ModCat.projection (family M e) j
    have z := (IsZero.iff_id_eq_zero V).mp (ModCat.offDiagonal (family M e) i j ne)
    let P := actionComponent k M.exactAction (e j)
    let y : P.FullSubcategory := (F.obj.toFunctor.obj x) j
    have t : IsZero y := (IsZero.iff_id_eq_zero y).mpr
      (congrArg (fun u : V ⟶ V => u.hom.hom.app x) z)
    exact P.ι.map_isZero t
  exact a.symm ≪≫ (inclusionProjection (family M e) i ▷ᵢ U) ≪≫ Bicategory.leftUnitor _

/-- The coordinate of the inverse equivalence is the right adjoint projection. -/
def splitProjection (i : ι) :
    (equivalence M e).inv ≫ ModCat.projection (family M e) i ≅ projection M (e i) :=
  Bicategory.conjugateIsoEquiv
    ((inclusionAdjunction (family M e) i).comp (equivalence M e).adj)
    (ModCat.adjunction (adj M (e i))) (restriction M e i).symm

/-- The tuple of right adjoints gives the inverse to assembly. -/
def splitComparison : split M e ≅ (equivalence M e).inv :=
  (productCone (family M e)).isoMk (fun i =>
    tupleProjection (family M e) (fun j => projection M (e j)) i ≪≫ (splitProjection M e i).symm)

instance split_isEquivalence : (split M e).obj.toFunctor.IsEquivalence := by
  let T := (rightExactModuleFunctor C M (sum (family M e)) k).ι ⋙ ModuleFunctor.forget
  let a : (assembly M e).inverse.toFunctor ≅ (split M e).obj.toFunctor :=
    T.mapIso (splitComparison M e).symm
  exact Functor.isEquivalence_of_iso a

/-- Splitting the assembled family recovers that family. -/
def roundTrip : assemble M e ≫ split M e ≅ 𝟙 (sum (family M e)) :=
  (assemble M e ◁ᵢ splitComparison M e) ≪≫ (equivalence M e).unit.symm

/-- Assembling the components of an object recovers the object. -/
def splitAssemble : split M e ≫ assemble M e ≅ 𝟙 M :=
  (splitComparison M e ▷ᵢ assemble M e) ≪≫ (equivalence M e).counit

/-- Both systems of inclusion–projection composites have the same matrix. -/
def entry (i j : ι) :
    M.componentInclusion (e i) ≫ projection M (e j) ≅
      inclusion (family M e) i ≫ ModCat.projection (family M e) j :=
  let q := equivalence M e
  ((restriction M e i).symm ▷ᵢ projection M (e j)) ≪≫
    ((inclusion (family M e) i ≫ assemble M e) ◁ᵢ (splitProjection M e j).symm) ≪≫
      (directSum (family M e)).compositeIso
        (Bicategory.Equivalence.mkOfAdjointifyCounit q.counit.symm q.unit.symm) i j

/-- The projection onto an included orbit is the identity. -/
def diagonal (o : ActionOrbit k M.exactAction) :
    M.componentInclusion o ≫ projection M o ≅ 𝟙 (M.component o) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M.carrier)
  let e := (Finite.equivFin (ActionOrbit k M.exactAction)).symm
  rw [← e.apply_symm_apply o]
  exact entry M e _ _ ≪≫ inclusionProjection (family M e) _

/-- Orthogonality of the action components implies vanishing after projection. -/
theorem offDiagonal {i j : ActionOrbit k M.exactAction} (h : i ≠ j) :
    IsZero (M.componentInclusion i ≫ projection M j) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M.carrier)
  let e := (Finite.equivFin (ActionOrbit k M.exactAction)).symm
  have ne : e.symm i ≠ e.symm j := e.symm.injective.ne h
  rw [← e.apply_symm_apply i, ← e.apply_symm_apply j]
  exact (ModCat.offDiagonal (family M e) _ _ ne).of_iso (entry M e _ _)

/-- The actual direct sum of the category's orbit subcategories. -/
def decomposition : DirectSum (family M e) M :=
  let q := equivalence M e
  (directSum (family M e)).transport
    (Bicategory.Equivalence.mkOfAdjointifyCounit q.counit.symm q.unit.symm)

end OrbitSum

end Components

variable [FiniteMultitensorCategory k C] [IsAlgClosed k] (M : ModCat.{u,u+1} k C)

/-- An indecomposable nonzero module category has simple identity. -/
theorem simple_of_indecomposable [Nonempty (SimpleClass M)]
    (h : IsIndecomposableModuleCategory k C M) : SimpleObject M := by
  let := DualModuleCategory.finiteTensorOfExact k M.exactAction h
  have unitSimple (E : Type (max (u+1) t)) [Category.{u+1} E] [FiniteTensorCategory k E] :
      Simple (𝟙_ E) := RingCategory.simpleUnit k
  let := unitSimple (DualModuleCategory C M k)
  exact simple_obj (mopEquiv (RightExactModuleFunctor C M M k)).inverse
    (𝟙_ (DualModuleCategory C M k))

/-- Every orbit gives a simple object of the bicategory. -/
theorem simple_component (o : ActionOrbit k M.exactAction) : SimpleObject (component M o) := by
  let : Nonempty (SimpleClass (component M o)) :=
    actionComponent.nonempty_simpleClass k M.exactAction o
  exact simple_of_indecomposable _ (actionComponent.indecomposable k M.exactAction o)

/-- Finite semisimple module categories split as finite sums of simple objects. -/
theorem hasSimpleDecompositions : HasSimpleDecompositions (ModCat.{u,u+1} k C) := by
  intro N
  let := DualModuleCategory.finite_orbits k N.exactAction
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (ActionOrbit k N.exactAction)
  exact ⟨n, OrbitSum.family N e.symm, fun i => simple_component N (e.symm i),
    ⟨OrbitSum.decomposition N e.symm⟩⟩

end CatLib.TwoCategory.ModCat
