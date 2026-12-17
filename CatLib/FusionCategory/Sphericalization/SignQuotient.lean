/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:11:18 +08:00
-/
module

public import CatLib.FusionCategory.BosonAlgebra
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.TensorCategory.Deequivariantization.Fusion
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-! # The central quotient by a negative order-two boson

For a negative central object `b` of square one with trivial self-braiding,
the algebra `1 ⊕ b` in the center is connected étale. Its image in the base
is still separable and connected. The relative tensor product on its right
modules gives a fusion category and free induction is strong monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.SignQuotient

open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped CentralMonObj
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts
set_option backward.isDefEq.respectTransparency false

variable {T : Type 1} [Category.{0} T] [FusionCategory ℂ T]
variable (p : PivotalStructure T) (b : Center T) (e : b ⊗ b ≅ 𝟙_ (Center T))
  (self : (β_ b b).hom = 𝟙 _) (neg : pivotalDimension ℂ p b.1 = -1)

attribute [local instance] centerRigid
local instance isCenterFusion : IsFusionCategory ℂ (Center T) := fusionCategory_center ℂ T
local instance centerFusion : FusionCategory ℂ (Center T) := FusionCategory.center ℂ T

include e in
theorem invertibleSign : IsTensorInvertible b.1 :=
  ⟨b.1, ⟨(Center.forget T).mapIso e⟩, ⟨(Center.forget T).mapIso e⟩⟩

include e in
theorem simpleSign : Simple b.1 := by
  let : Simple (𝟙_ T) := FusionCategory.simpleUnit ℂ
  exact (invertibleSign b e).simple

include neg in
theorem ne_unit : ¬ Nonempty (b.1 ≅ 𝟙_ T) := by
  rintro ⟨f⟩
  have h : pivotalDimension ℂ p b.1 = pivotalDimension ℂ p (𝟙_ T) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := T)).symm (pivotalDimension_iso p f)
  rw [neg, pivotalDimension_unit] at h
  norm_num at h

/-- The order-two algebra in the center, before applying the forgetful functor. -/
def centralAlgebra : Mon (Center T) :=
  letI := BosonAlgebra.algebra e self
  ⟨(𝟙_ (Center T)) ⊞ b⟩

instance : IsCommMonObj (centralAlgebra b e self).X :=
  ⟨BosonAlgebra.product_comm e self⟩

/-- The underlying algebra for central condensation. -/
def algebra : Mon T := (Center.forget T).mapMon.obj (centralAlgebra b e self)

instance : CentralMonObj (algebra b e self).X :=
  CentralMonObj.ofCenter (centralAlgebra b e self)

include neg in
theorem separable : IsSeparableAlgebraObject (algebra b e self).X := by
  let : Simple (𝟙_ (Center T)) := FusionCategory.simpleUnit ℂ
  let : Simple b := (show IsTensorInvertible b from ⟨b, ⟨e⟩, ⟨e⟩⟩).simple
  have h : ¬ Nonempty (b ≅ 𝟙_ (Center T)) :=
    fun ⟨f⟩ => ne_unit p b neg ⟨(Center.forget T).mapIso f⟩
  let := BosonAlgebra.algebra e self
  have et : IsConnectedEtaleAlgebraObject ℂ (centralAlgebra b e self).X :=
    BosonAlgebra.connectedEtale e self h
  exact et.1.2.map (Center.forget T) (centralAlgebra b e self).X

/-- The underlying object of the quotient algebra is the sum of the unit and the sign. -/
def algebraIso : (algebra b e self).X ≅ (𝟙_ T) ⊞ b.1 :=
  (Center.forget T).mapBiprod (𝟙_ (Center T)) b

include neg in
theorem connected : Module.finrank ℂ (𝟙_ T ⟶ (algebra b e self).X) = 1 := by
  let := simpleSign b e
  exact (Linear.homCongr ℂ (Iso.refl _) (algebraIso b e self)).finrank_eq.trans
    (BosonAlgebra.connected (ne_unit p b neg))

/-- The central quotient, realized by right modules. -/
def Modules (p : PivotalStructure T) (b : Center T) (e : b ⊗ b ≅ 𝟙_ (Center T))
    (self : (β_ b b).hom = 𝟙 _) (_neg : pivotalDimension ℂ p b.1 = -1) :=
  RightModules (algebra b e self).X

local notation "M" => Modules p b e self neg
local notation "A" => Mon.X (algebra b e self)

instance : Category M := inferInstanceAs (Category (RightModules A))

instance fusion : FusionCategory ℂ M :=
  CentralMonObj.fusionOfConnected ℂ A (separable p b e self neg) (connected p b e self neg)

/-- Free induction to the central quotient. -/
def free : T ⥤ M := (rightModuleMonad A).free

instance : (free p b e self neg).Monoidal := CentralMonObj.freeMonoidal A
instance : (free p b e self neg).Additive := inferInstanceAs (rightModuleMonad A).free.Additive
instance : (free p b e self neg).Linear ℂ := inferInstanceAs ((rightModuleMonad A).free.Linear ℂ)

/-- The right adjoint to induction. -/
def forget : M ⥤ T := (rightModuleMonad A).forget

instance : (forget p b e self neg).Faithful :=
  inferInstanceAs (rightModuleMonad A).forget.Faithful

instance : (forget p b e self neg).Additive :=
  inferInstanceAs (rightModuleMonad A).forget.Additive

def adjunction : free p b e self neg ⊣ forget p b e self neg :=
  RightModules.freeAdjunction A

/-- The underlying object of a free module contains two summands. -/
def freeIso (X : T) :
    (forget p b e self neg).obj ((free p b e self neg).obj X) ≅ X ⊞ (X ⊗ b.1) :=
  whiskerLeftIso X (algebraIso b e self) ≪≫
    (tensorLeft X).mapBiprod (𝟙_ T) b.1 ≪≫ biprod.mapIso (ρ_ X) (Iso.refl _)

end CatLib.SignQuotient
