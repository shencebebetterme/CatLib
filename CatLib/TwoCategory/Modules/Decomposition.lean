/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:06:42 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Sums
public import CatLib.TwoCategory.Modules.Presentation
public import CatLib.TensorCategory.Module.DualProjectors

/-! # Decomposition of a finite semisimple module category

The components of an exact module are its action orbits on simple
objects (EGNO §§7.6 and 7.12). We promote the internal decomposition to
a direct sum in the bicategory of module categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u t

variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Type t} [Category.{u} C] [MultifusionCategory k C]
  (M : ModCat.{u,u+1} k C)

omit [IsAlgClosed k] in
theorem support_eq (S : Set (SimpleClass M)) : simpleSupportIn S = simpleSupport S := by
  funext X
  apply propext
  constructor
  · rintro h i ⟨f,hf⟩
    exact h i ⟨_, f, 𝟙 _, mono_of_nonzero_from_simple hf, inferInstance⟩
  · rintro h i ⟨Y,g,p,hg,hp⟩
    let : Projective i.rep := projective_of_semisimple M.semisimple _
    let f := Projective.factorThru (𝟙 i.rep) p
    apply h i
    exact ⟨f ≫ g, fun z => id_nonzero i.rep (by
      have : f = 0 := (cancel_mono g).mp (by simpa using z)
      rw [← Projective.factorThru_comp (𝟙 i.rep) p]
      change f ≫ p = _
      rw [this, zero_comp])⟩

omit [IsAlgClosed k] in
theorem supported (S : Set (SimpleClass M)) (P : ObjectProperty M) [P.IsSerreClass]
    (e : P = simpleSupport S) :
    FiniteAbelianCategory k P.FullSubcategory ∧ ∀ x : P.FullSubcategory, IsFiniteSemisimple x := by
  subst P
  let (i : SimpleClass M) : Projective i.rep := projective_of_semisimple M.semisimple _
  exact ⟨simpleSupport.finiteAbelian S k M.semisimple, simpleSupport.semisimple S M.semisimple⟩

/-- The module category supported on a single action orbit. -/
def component (o : ActionOrbit k M.exactAction) : ModCat.{u,u+1} k C := by
  let P := actionComponent k M.exactAction o
  have e := supported M _ P (support_eq M {i | Quotient.mk _ i = o})
  letI := e.1
  letI := fullSubcategoryAction P (actionComponent.stable k M.exactAction o)
  letI := actionComponent.linearModuleCategory k M.exactAction o
  exact of k C P.FullSubcategory e.2

/-- Its full inclusion intertwines the actions by the identity lineator. -/
def componentInclusion (o : ActionOrbit k M.exactAction) : component M o ⟶ M :=
  ⟨fullSubcategoryModuleInclusion _ (actionComponent.stable k M.exactAction o),
    inferInstanceAs (PreservesFiniteColimits (actionComponent k M.exactAction o).ι),
    inferInstanceAs ((actionComponent k M.exactAction o).ι.Linear k)⟩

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
  induction o using Quotient.inductionOn with
  | _ i =>
    let P := actionComponent k M.exactAction (Quotient.mk _ i)
    let x : P.FullSubcategory := ⟨i.rep, (simpleSupportIn_rep_iff _ _).mpr rfl⟩
    let : Simple x := @Functor.simple_of_simple_obj _ _ _ _ _ _ P.ι _ _ _ _ x
      (inferInstanceAs (Simple i.rep))
    let : Nonempty (SimpleClass (component M (Quotient.mk _ i))) := ⟨SimpleClass.of x⟩
    exact simple_of_indecomposable _ (actionComponent.indecomposable k M.exactAction _)

namespace OrbitSum
open ModuleAdjunction

/-- The right adjoint of the inclusion retains the component at an orbit. -/
def projection (o : ActionOrbit k M.exactAction) : M ⟶ M.component o :=
  (RightExactModuleFunctor.rightAdjointData (M.componentInclusion o) M.exactAction).1

def adj (o : ActionOrbit k M.exactAction) :
    RightExactModuleFunctor.AdjunctionData (M.componentInclusion o) (projection M o) :=
  (RightExactModuleFunctor.rightAdjointData (M.componentInclusion o) M.exactAction).2

/-- A component inclusion is fully faithful, so its adjunction unit is invertible. -/
def diagonal (o : ActionOrbit k M.exactAction) :
    M.componentInclusion o ≫ projection M o ≅ 𝟙 (M.component o) := by
  let U := M.componentInclusion o
  let d := adj M o
  letI : U.obj.toFunctor.Full :=
    inferInstanceAs (actionComponent k M.exactAction o).ι.Full
  letI : U.obj.toFunctor.Faithful :=
    inferInstanceAs (actionComponent k M.exactAction o).ι.Faithful
  let e : (ModuleFunctor.id C (component M o)).toFunctor ≅
      (U ≫ projection M o).obj.toFunctor := asIso d.adj.unit
  have h : IsModuleNatTrans C e.hom :=
    (moduleUnit (P := U.obj) (Q := (projection M o).obj) d.adj d.mate).comm
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk e h (IsModuleNatTrans.inv e h))).symm

omit [IsAlgClosed k] in
/-- Orthogonality of the action components implies vanishing after projection. -/
theorem offDiagonal {i j : ActionOrbit k M.exactAction} (h : i ≠ j) :
    IsZero (M.componentInclusion i ≫ projection M j) := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  apply NatTrans.ext
  funext x
  let y := (M.componentInclusion i).obj.toFunctor.obj x
  let z := (projection M j).obj.toFunctor.obj y
  change 𝟙 z = 0
  apply ((adj M j).adj.homEquiv z y).symm.injective
  have hz : actionComponent k M.exactAction j ((M.componentInclusion j).obj.toFunctor.obj z) :=
    (show (actionComponent k M.exactAction j).FullSubcategory from z).property
  have hx : actionComponent k M.exactAction i y :=
    (show (actionComponent k M.exactAction i).FullSubcategory from x).property
  exact ((actionComponent.directSum k M.exactAction).orthogonal (Ne.symm h) hz hx _).trans
    ((actionComponent.directSum k M.exactAction).orthogonal (Ne.symm h) hz hx _).symm

variable {n : ℕ} (e : Fin n ≃ ActionOrbit k M.exactAction)

/-- The family of component categories in the selected numbering. -/
def family (i : Fin n) := M.component (e i)

/-- Assemble all the projections into a single module functor. -/
def split : M ⟶ sum (family M e) :=
  tupleHom (family M e) fun i => projection M (e i)

/-- All projections together separate morphisms, since every simple belongs
to some component and maps from simple objects separate morphisms. -/
theorem split_faithful : (split M e).obj.toFunctor.Faithful where
  map_injective {X Y f g} h := by
    apply Semisimple.map_ext_simple (𝟭 M.carrier) (M.semisimple X)
    intro i a
    let o : ActionOrbit k M.exactAction := Quotient.mk _ i
    have t : (projection M o).obj.toFunctor.map f = (projection M o).obj.toFunctor.map g := by
      have w : ∀ j : Fin n, (projection M (e j)).obj.toFunctor.map f =
          (projection M (e j)).obj.toFunctor.map g := fun j => congrFun h j
      obtain ⟨j,hj⟩ := e.surjective o
      rw [← hj]
      exact w j
    let x : M.component o :=
      (show (actionComponent k M.exactAction o).FullSubcategory from
        ⟨i.rep, (simpleSupportIn_rep_iff _ _).mpr rfl⟩)
    apply ((adj M o).adj.homEquiv x Y).injective
    change _ ≫ (projection M o).obj.toFunctor.map (a ≫ f) =
      _ ≫ (projection M o).obj.toFunctor.map (a ≫ g)
    rw [Functor.map_comp, Functor.map_comp, t]

open Bicategory

/-- Assemble the inclusions by the coproduct universal property. -/
def assemble : sum (family M e) ⟶ M :=
  (directSum (family M e)).toCoproductCocone.desc fun i => M.componentInclusion (e i)

/-- Restricting assembly to a single summand recovers its full inclusion. -/
def restriction (i : Fin n) :
    inclusion (family M e) i ≫ assemble M e ≅ M.componentInclusion (e i) :=
  (directSum (family M e)).toCoproductCocone.ιDesc (fun j => M.componentInclusion (e j)) i

/-- Both systems of inclusion–projection composites have the same matrix. -/
def entry (i j : Fin n) :
    M.componentInclusion (e i) ≫ projection M (e j) ≅
      inclusion (family M e) i ≫ ModCat.projection (family M e) j := by
  by_cases h : i = j
  · subst j
    exact diagonal M (e i) ≪≫ (inclusionProjection (family M e) i).symm
  · exact (offDiagonal M (e.injective.ne h)).iso (ModCat.offDiagonal (family M e) i j h)

/-- The identity matrix gives an invertible module transformation on the sum. -/
def roundTrip : assemble M e ≫ split M e ≅ 𝟙 (sum (family M e)) := by
  let p := directSum (family M e)
  refine p.toCoproductCocone.isoMk (fun i => ?_ ≪≫ (Bicategory.rightUnitor _).symm)
  refine (Bicategory.associator _ _ _).symm ≪≫ (restriction M e i ▷ᵢ split M e) ≪≫ ?_
  refine p.toProductCone.isoMk (fun j => ?_)
  exact Bicategory.associator _ _ _ ≪≫
    (M.componentInclusion (e i) ◁ᵢ tupleProjection (family M e) (fun l => projection M (e l)) j)
      ≪≫ entry M e i j

/-- Assembly is essentially surjective on simple objects. -/
theorem simple_image (i : SimpleClass M) :
    ∃ x, Nonempty ((assemble M e).obj.toFunctor.obj x ≅ i.rep) := by
  obtain ⟨j,hj⟩ := e.surjective (Quotient.mk _ i)
  let y : family M e j :=
    (show (actionComponent k M.exactAction (e j)).FullSubcategory from
      ⟨i.rep, (simpleSupportIn_rep_iff _ _).mpr hj.symm⟩)
  let T := (rightExactModuleFunctor C (family M e j) M k).ι ⋙ ModuleFunctor.forget
  exact ⟨(inclusion (family M e) j).obj.toFunctor.obj y,
    ⟨(T.mapIso (restriction M e j)).app y⟩⟩

/-- Assembly preserves biproducts, so the simple image calculation extends to all objects. -/
theorem assemble_essSurj : (assemble M e).obj.toFunctor.EssSurj where
  mem_essImage X := by
    obtain ⟨m,v,⟨a⟩⟩ := (M.semisimple X).exists_rep_decomposition
    choose W hW using fun j => simple_image M e (v j)
    exact ⟨⨁ W, ⟨(assemble M e).obj.toFunctor.mapBiproduct W ≪≫
      biproduct.mapIso (fun j => (hW j).some) ≪≫ a.symm⟩⟩

/-- The comparison is fully faithful because its composite with the faithful
splitting functor is isomorphic to the identity. -/
def equivalence : Bicategory.Equivalence (sum (family M e)) M := by
  let N := sum (family M e)
  let T := (rightExactModuleFunctor C N N k).ι ⋙ ModuleFunctor.forget
  let a : (assemble M e).obj.toFunctor ⋙ (split M e).obj.toFunctor ≅ 𝟭 N.carrier :=
    T.mapIso (roundTrip M e)
  let := split_faithful M e
  let eq : (assemble M e).obj.toFunctor.IsEquivalence := {
    full := Functor.Full.of_comp_faithful_iso a
    faithful := Functor.Faithful.of_comp_iso a
    essSurj := assemble_essSurj M e }
  exact ofModuleEquivalence { (assemble M e).obj with isEquivalence := eq }

/-- The actual direct sum of the category's orbit subcategories. -/
def decomposition : DirectSum (family M e) M :=
  let q := equivalence M e
  (directSum (family M e)).transport
    (Bicategory.Equivalence.mkOfAdjointifyCounit q.counit.symm q.unit.symm)

end OrbitSum

/-- Finite semisimple module categories split as finite sums of simple objects. -/
theorem hasSimpleDecompositions : HasSimpleDecompositions (ModCat.{u,u+1} k C) := by
  intro N
  let := DualModuleCategory.finite_orbits k N.exactAction
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (ActionOrbit k N.exactAction)
  exact ⟨n, OrbitSum.family N e.symm, fun i => simple_component N (e.symm i),
    ⟨OrbitSum.decomposition N e.symm⟩⟩

end CatLib.TwoCategory.ModCat
