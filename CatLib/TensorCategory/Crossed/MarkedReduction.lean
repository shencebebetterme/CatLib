/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:22:33 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.GaugingClasses
public import CatLib.TensorCategory.Crossed.TannakianEmbedding

/-! # A twisted-local representative for each marked category

We record the two equations specifying the grading and the crossings.
The braided descent functor respects the marking up to a monoidal natural
isomorphism, so the resulting crossed class maps back to the given class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging.Marked

open CategoryTheory MonoidalCategory BraidedCategory RightModules FiniteGroupRepresentations
open GaloisAlgebra Deequivariantization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    (Y : Marked.{v,w} k G)

local notation "F" => Y.inclusion
local notation "A" => algebra F
local notation "D" => Modules F
local notation "ρ" => mapAction F (functionAlgebra k G) (rightTranslation k G)

/-- A class represented by the module category with the twisted-local
grading and the crossings induced from the ambient braiding. -/
def IsReduction (x : CrossedClasses.{v,w} k G) : Prop :=
  let et := functionAlgebra_connectedEtale F
  letI := et.1.1
  letI := RightModules.fusion k (A).X et
  letI := SimpleClass.fintype k D
  letI : CentralMonObj (A).X := braidedCentralMonObj A
  letI : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  letI := Deequivariantization.action F
  letI : RigidCategory D := (RightModules.fusion k (A).X et).rigid
  letI : MonoidalPreadditive D := (RightModules.fusion k (A).X et).monoidalPreadditive
  letI : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A ρ
  ∃ (γ : FusionGrading k D G) (b : CrossedBraiding γ),
    (∀ g M, γ.component k D g M ↔ IsTwistedLocal A ρ g M) ∧
    (∀ g M N (m : γ.component k D g M), tensorQuotient M N ≫ (b.cross m N).hom.f =
      (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M) ∧
    x = Quot.mk _ ({ carrier := D, grading := γ, crossing := b } : Crossed.{v,w} k G)

variable [NeZero (Fintype.card G : k)]

/-- The inverse of gauging exists on marked representatives. -/
theorem exists_reduction :
    ∃ x : CrossedClasses.{v,w} k G, Y.IsReduction x ∧ equivariantize x = Quot.mk _ Y := by
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := RightModules.fusion k (A).X et
  let := SimpleClass.fintype k D
  let : CentralMonObj (A).X := braidedCentralMonObj A
  let : IsCentralAction A ρ := ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
  let := Deequivariantization.action F
  let : RigidCategory D := (RightModules.fusion k (A).X et).rigid
  let : MonoidalPreadditive D := (RightModules.fusion k (A).X et).monoidalPreadditive
  let : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A ρ
  obtain ⟨γ,b,c,q,_⟩ := exists_crossed_recovery F
  let X : Crossed.{v,w} k G := { carrier := D, grading := γ, crossing := b }
  refine ⟨Quot.mk _ X, ⟨γ,b,c,q,rfl⟩, Eq.symm (Quot.sound (r := Marked.Equivalent) ?_)⟩
  let := b.gauging
  let := comparisonMonoidal A ρ
  obtain ⟨i,hi⟩ := Deequivariantization.exists_gaugedRepIso F b
  let e := Deequivariantization.recovery F
  let br : e.functor.Braided := {
    toMonoidal := comparisonMonoidal A ρ
    braided := comparison_braided_of_quotient k A et ρ b q }
  have lin : e.functor.Linear k := ⟨fun f r => EquivariantObject.Hom.ext
    (Monad.Algebra.Hom.ext (MonoidalLinear.smul_whiskerRight r f (A).X))⟩
  exact ⟨e.functor,e.isEquivalence_functor,br,lin,i.symm,inferInstanceAs i.inv.IsMonoidal⟩

end CatLib.Gauging.Marked
