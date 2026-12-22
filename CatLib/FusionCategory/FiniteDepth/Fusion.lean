/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:01:49 +08:00
-/
module

public import CatLib.FusionCategory.FiniteDepth.Summands
public import CatLib.CategoryTheory.Monoidal.Duality.Retract

/-! # The fusion envelope of a self-dual object of finite depth -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteDepth
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    {k : Type} [Field k] [Preadditive C] [Linear k C] {I : Type} {X : C}

variable (X) [ExactPairing X X]

def power (n : ℕ) : Part X := ⟨tensorPowerObject X n,n,⟨Retract.refl _⟩⟩

@[instance_reducible] def pairing : ExactPairing (basic X) (basic X) where
  coevaluation' := ObjectProperty.homMk (η_ X X)
  evaluation' := ObjectProperty.homMk (ε_ X X)
  evaluation_coevaluation' := by apply ObjectProperty.hom_ext; exact ExactPairing.evaluation_coevaluation X X
  coevaluation_evaluation' := by apply ObjectProperty.hom_ext; exact ExactPairing.coevaluation_evaluation X X

@[instance_reducible] def right : ∀ n, HasRightDual (power X n)
  | 0 => inferInstanceAs (HasRightDual (𝟙_ (Part X)))
  | n+1 => by
    let : HasRightDual (basic X) := { rightDual := basic X, exact := pairing X }
    let := right n
    exact hasRightDualTensor (X:=basic X) (Y:=power X n)

@[instance_reducible] def left : ∀ n, HasLeftDual (power X n)
  | 0 => inferInstanceAs (HasLeftDual (𝟙_ (Part X)))
  | n+1 => by
    let : HasLeftDual (basic X) := { leftDual := basic X, exact := pairing X }
    let := left n
    exact hasLeftDualTensor (X:=basic X) (Y:=power X n)

variable {X} (D : System k I X) [MonoidalPreadditive C]

omit [ExactPairing X X] [MonoidalPreadditive C] in
theorem retract_power (Y : Part X) :
    ∃ n, Nonempty (Retract ((Mat_.embedding (Part X)).obj Y)
      ((Mat_.embedding (Part X)).obj (power X n))) := by
  obtain ⟨n,⟨p⟩⟩ := Y.property
  let r : Retract Y (power X n) :=
    ⟨ObjectProperty.homMk p.i,ObjectProperty.homMk p.r,by apply ObjectProperty.hom_ext; exact p.retract⟩
  exact ⟨n,⟨r.map _⟩⟩

namespace System

@[instance_reducible] def rigid : letI := D.schur.abelian; RigidCategory (Envelope X) := by
  let := D.schur.abelian
  let F := Mat_.embedding (Part X)
  let rightD (Y : Part X) : HasRightDual (F.obj Y) := by
    let n := (retract_power Y).choose
    let := right X n
    let : HasRightDual (F.obj (power X n)) := {
      rightDual := F.obj ((power X n)ᘁ : Part X)
      exact := AdditiveEnvelope.singletonPairing _ _ }
    exact RetractDuality.rightDual (retract_power Y).choose_spec.some
  let leftD (Y : Part X) : HasLeftDual (F.obj Y) := by
    let n := (retract_power Y).choose
    let := left X n
    let : HasLeftDual (F.obj (power X n)) := {
      leftDual := F.obj (ᘁ(power X n) : Part X)
      exact := AdditiveEnvelope.singletonPairing _ _ }
    exact RetractDuality.leftDual (retract_power Y).choose_spec.some
  exact {
    rightDual M := hasRightDualOfBiproduct _ (Mat_.isoBiproductEmbedding M)
    leftDual M := hasLeftDualOfBiproduct _ (Mat_.isoBiproductEmbedding M) }

variable [Finite I] [MonoidalLinear k C]

@[instance_reducible] def fusion
    (u : Function.Bijective (algebraMap k (End (𝟙_ C)))) : FusionCategory k (Envelope X) := by
  let := D.schur.abelian
  let := D.rigid
  have fin := D.schur.finiteAbelian
  have tens : IsMultitensorCategory k (Envelope X) :=
    { D.schur.locallyFinite, (inferInstance : MonoidalLinear k (Envelope X)) with }
  have hu := (bijective_algebraMap_end_map_iff k (summand X).ι
    (summand X).fullyFaithfulι (𝟙_ (Part X))).mp u
  have h := (bijective_algebraMap_end_map_iff k (Mat_.embedding (Part X))
    (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _) (𝟙_ (Part X))).mpr hu
  have : IsFusionCategory k (Envelope X) :=
    { tens, fin with semisimple := D.schur.semisimple, unit_scalars := h }
  exact FusionCategory.ofExisting k _

end System

end CatLib.FiniteDepth
