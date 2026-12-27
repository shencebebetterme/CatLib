/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:10:47 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging.Marked
public import CatLib.TensorCategory.Crossed.TannakianEmbedding

/-! # The crossed fiber of a marked braided category

The algebra of functions and its translations determine the category of
right modules, its tensor product and the group action. A presentation of
the grading and the crossings is required to agree with twisted locality
and with the braiding on the balanced quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging.Marked

open CategoryTheory MonoidalCategory BraidedCategory RightModules FiniteGroupRepresentations
open GaloisAlgebra Deequivariantization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    (Y : Marked.{v,w} k G)

/-- The marked image of the algebra of functions on the group. -/
abbrev functions := algebra Y.inclusion

/-- Right translation, acting on the marked algebra. -/
abbrev translations := mapAction Y.inclusion (functionAlgebra k G) (rightTranslation k G)

/-- Right modules over the marked algebra. -/
abbrev Fiber := Modules Y.inclusion

local notation "A" => Y.functions
local notation "D" => Y.Fiber
local notation "ρ" => Y.translations

scoped instance commFunctions : IsCommMonObj (A).X :=
  (functionAlgebra_connectedEtale Y.inclusion).1.1

scoped instance fiberFusion : FusionCategory k D :=
  RightModules.fusion k (A).X (functionAlgebra_connectedEtale Y.inclusion)

scoped instance fiberRigid : RigidCategory D := (fiberFusion Y).rigid

scoped instance fiberMonoidalPreadditive : MonoidalPreadditive D :=
  (fiberFusion Y).monoidalPreadditive

scoped instance fiberSimples : Fintype (SimpleClass D) := SimpleClass.fintype k D

scoped instance centralFunctions : CentralMonObj (A).X := braidedCentralMonObj A

scoped instance centralTranslations : IsCentralAction A ρ :=
  ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩

scoped instance fiberAction : CategoricalGroupAction G D := action Y.inclusion

scoped instance fiberTensorAction : TensorGroupAction k G D :=
  GaloisAlgebra.tensorAction k A ρ

/-- A descent presentation on the specified right module category. -/
structure Reduction where
  grading : FusionGrading k D G
  crossing : CrossedBraiding grading
  component (g : G) (M : D) : grading.component k D g M ↔ IsTwistedLocal A ρ g M
  quotient (g : G) (M N : D) (m : grading.component k D g M) :
    tensorQuotient M N ≫ (crossing.cross m N).hom.f =
      (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M

variable {Y}

/-- Use the specified grading and crossing on the fiber. -/
def Reduction.crossed (R : Y.Reduction) : Crossed.{v,w} k G :=
  { carrier := D, grading := R.grading, crossing := R.crossing }

variable (Y) [NeZero (Fintype.card G : k)]

/-- Twisted-local descent provides a presentation for every marking. -/
def reduction : Y.Reduction := by
  classical
  exact Classical.choice (show Nonempty Y.Reduction from by
    obtain ⟨γ,b,c,q,_⟩ := exists_crossed_recovery Y.inclusion
    exact ⟨γ,b,c,q⟩)

end CatLib.Gauging.Marked
