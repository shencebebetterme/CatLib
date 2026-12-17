/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:26:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TranslatedProduct

/-! # Clifford theory on equivalence classes of neutral components

Galindo, *Clifford theory for tensor categories*, Theorem 1.5, for
finite semisimple module categories over faithfully graded fusion categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
open MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
variable {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (ss : ∀ m : M, IsFiniteSemisimple m)
attribute [local instance] SubcategoryAction.left SubcategoryAction.submodule neutralFusionCategory
local notation "D" => FusionGrading.component k C γ 1
local notation "S" i:max => simpleActionOrbit (γ.Component 1) i
local notation "N" i:max => neutralSupport γ ss i
local notation "K" i:max => ObjectProperty.FullSubcategory (N i)
set_option maxHeartbeats 1400000
open SubcategoryAction

/-- A change of the second input by an equivalence preserves the translated
module category up to equivalence, with its left action. -/
def Translates.compare [FiniteAbelianCategory k M] (hf : γ.IsFaithful)
    {g : G} {i j p q : SimpleClass M} (a : γ.Translates g i p) (b : γ.Translates g j q)
    (F : ModuleEquivalence (γ.Component 1) (K i) (K j)) :
    ModuleEquivalence (γ.Component 1) (K p) (K q) := by
  let (t : SimpleClass M) : Projective t.rep := projective_of_semisimple ss _
  let (t : SimpleClass M) := γ.neutralBlockLinear ss t
  let : F.toFunctor.Linear k := ModuleFunctor.linearOfAction k F.toModuleFunctor
  have rex (t : SimpleClass M) (X : γ.Component 1) :
      rightExactLinear k (K t) (K t) (actionLeft (K t) X) := by
    let (m : K t) : Projective m := projective_of_semisimple (simpleSupport.semisimple _ ss) m
    exact ⟨(exact_of_all_projective _).2, inferInstance⟩
  exact (a.slices ss hf).compare (b.slices ss hf) F (rex p) (rex q)

/-- Identify components precisely when there exists a neutral module equivalence. -/
def moduleRelation : Setoid (SimpleClass M) where
  r i j := Nonempty (ModuleEquivalence (γ.Component 1) (K i) (K j))
  iseqv := ⟨fun _ => ⟨ModuleEquivalence.refl _ _⟩, fun ⟨a⟩ => ⟨a.inverse⟩,
    fun ⟨a⟩ ⟨b⟩ => ⟨a.trans b⟩⟩

/-- Galindo's Ω, distinguishing components only up to module equivalence. -/
abbrev Omega := Quotient (γ.moduleRelation ss)

abbrev modulePoint (i : SimpleClass M) : γ.Omega ss := Quotient.mk _ i

theorem point_eq (i j : SimpleClass M) :
    γ.modulePoint ss i = γ.modulePoint ss j ↔
      Nonempty (ModuleEquivalence (γ.Component 1) (K i) (K j)) := Quotient.eq

theorem point_eq_of_neutral {i j : SimpleClass M} (a : γ.Translates 1 i j) :
    γ.modulePoint ss i = γ.modulePoint ss j := by
  apply (γ.point_eq ss i j).mpr
  have eq : S i = S j := by
    ext t
    rw [neutral_orbit, neutral_orbit]
    exact ⟨fun b => a.unique ss b, fun b => by simpa using a.trans ss b⟩
  have same (P Q : ObjectProperty M) [Stable (D) P] [Stable (D) Q] (e : P = Q) :
      Nonempty (ModuleEquivalence (γ.Component 1) P.FullSubcategory Q.FullSubcategory) := by
    subst Q
    exact ⟨ModuleEquivalence.refl _ _⟩
  exact same (N i) (N j) (congrArg simpleSupport eq)

variable [FiniteAbelianCategory k M] (hf : γ.IsFaithful)

def onClasses (g : G) : γ.Omega ss → γ.Omega ss :=
  Quotient.lift (fun i => γ.modulePoint ss (Translates.total ss hf g i).choose) (by
    rintro i j ⟨F⟩
    exact (γ.point_eq ss _ _).mpr ⟨Translates.compare γ ss hf
      (Translates.total ss hf g i).choose_spec (Translates.total ss hf g j).choose_spec F⟩)

theorem onClasses_eq {g : G} {i j : SimpleClass M} (a : γ.Translates g i j) :
    γ.onClasses ss hf g (γ.modulePoint ss i) = γ.modulePoint ss j :=
  γ.point_eq_of_neutral ss ((Translates.total ss hf g i).choose_spec.unique ss a)

/-- The action `g · [N] = [C_g ⊠_{C₁} N]`. -/
@[instance_reducible] def classAction : MulAction G (γ.Omega ss) where
  smul := γ.onClasses ss hf
  one_smul := Quotient.ind fun i => γ.onClasses_eq ss hf (.refl i)
  mul_smul g h := Quotient.ind fun i => by
    obtain ⟨j, a⟩ := Translates.total ss hf h i
    obtain ⟨l, b⟩ := Translates.total ss hf g j
    change γ.onClasses ss hf (g*h) (γ.modulePoint ss i) =
      γ.onClasses ss hf g (γ.onClasses ss hf h (γ.modulePoint ss i))
    rw [γ.onClasses_eq ss hf a, γ.onClasses_eq ss hf b, γ.onClasses_eq ss hf (a.trans ss b)]

/-- Clifford's transitivity theorem on *equivalence classes*. -/
theorem class_pretransitive (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) :
    letI := γ.classAction ss hf
    MulAction.IsPretransitive G (γ.Omega ss) := by
  let := γ.classAction ss hf
  constructor
  refine Quotient.ind fun i => Quotient.ind fun j => ?_
  obtain ⟨g,a⟩ := Translates.exists_degree (γ := γ) (i := i) (j := j) (irr.exists_translate_epi ss i j)
  exact ⟨g, γ.onClasses_eq ss hf a⟩

def classStabilizer (i : SimpleClass M) : Subgroup G :=
  letI := γ.classAction ss hf
  MulAction.stabilizer G (γ.modulePoint ss i)

theorem inertia_le (i : SimpleClass M) : γ.inertia ss i ≤ γ.classStabilizer ss hf i :=
  fun {_} h => γ.onClasses_eq ss hf h

end CatLib.FusionGrading
