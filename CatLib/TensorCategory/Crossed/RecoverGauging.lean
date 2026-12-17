/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:13:02 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.GaugedRegularAlgebra
public import CatLib.TensorCategory.Crossed.CrossedEquivalence
public import CatLib.TensorCategory.Crossed.RecoveryDescent

/-! # Recovery of the braided crossed category after gauging

The equivariant tensor equivalence obtained from the induced unit and the
function algebra intertwines the crossed braidings. We transport the
braided descent equation through the equivariant projection formula and
then detect the degrees and crossings on induced objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding

open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject
open Deequivariantization FiniteGroupRepresentations RightModules GaloisAlgebra BraidedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 512

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] {γ : FusionGrading k C G}
    [NeZero (Fintype.card G : k)] (B : CrossedBraiding γ)

local notation "F" => gaugedRep k G C
local notation "A" => algebra F
local notation "D" => Deequivariantization.Modules F
local notation "σ" => mapAction F (functionAlgebra k G) (rightTranslation k G)

/-- De-equivariantizing a gauging along the canonical marked copy of
Rep(G) recovers the original category as a braided G-crossed category. -/
theorem exists_crossed_equivalence :
    letI := B.gauging
    letI := B.gaugedRepBraided
    letI : (F).Full := (gaugedRepFullyFaithful (k:=k) (G:=G) (C:=C)).full
    letI : (F).Faithful := (gaugedRepFullyFaithful (k:=k) (G:=G) (C:=C)).faithful
    let et := functionAlgebra_connectedEtale F
    letI := et.1.1
    letI := RightModules.fusion k (A).X et
    letI := SimpleClass.fintype k D
    letI : CentralMonObj (A).X := braidedCentralMonObj A
    letI : IsCentralAction A σ := ⟨fun g X => braiding_naturality_left (actHom A σ g) X⟩
    letI := Deequivariantization.action F
    letI : RigidCategory D := (RightModules.fusion k (A).X et).rigid
    letI : MonoidalPreadditive D := (RightModules.fusion k (A).X et).monoidalPreadditive
    letI : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A σ
    ∃ (τ : FusionGrading k D G) (b : CrossedBraiding τ),
      (∀ g M, τ.component k D g M ↔ IsTwistedLocal A σ g M) ∧
      (∀ g M N (m : τ.component k D g M), tensorQuotient M N ≫ (b.cross m N).hom.f =
        (β_ M.A N.A).hom ≫ tensorQuotient ((twist A σ g).obj N) M) ∧
      Nonempty (CrossedEquivalence B b) := by
  let := B.gauging
  let := B.gaugedRepBraided
  let : (F).Full := (gaugedRepFullyFaithful (k:=k) (G:=G) (C:=C)).full
  let : (F).Faithful := (gaugedRepFullyFaithful (k:=k) (G:=G) (C:=C)).faithful
  let et := functionAlgebra_connectedEtale F
  let := et.1.1
  let := RightModules.fusion k (A).X et
  let := SimpleClass.fintype k D
  let : CentralMonObj (A).X := braidedCentralMonObj A
  let : IsCentralAction A σ := ⟨fun g X => braiding_naturality_left (actHom A σ g) X⟩
  let := Deequivariantization.action F
  let : RigidCategory D := (RightModules.fusion k (A).X et).rigid
  let : MonoidalPreadditive D := (RightModules.fusion k (A).X et).monoidalPreadditive
  let : TensorGroupAction k G D := GaloisAlgebra.tensorAction k A σ
  obtain ⟨τ,b,components,crossing,_⟩ := Deequivariantization.exists_crossed_recovery F
  let e := B.gaugedBaseChange
  have h := B.gaugedBaseChange_intertwines
  let J := recoveryOver e σ h
  let : J.toFunctor.Monoidal := recoveryOverMonoidal e σ h
  let : J.toFunctor.Linear k :=
    inferInstanceAs (((EquivariantObject.recovery G C).functor ⋙ e.functor).Linear k)
  have p : B.PreservesGauging b J.toModuleFunctor := by
    let := b.gauging
    exact recoveryOver_braiding e σ h (comparison_braided_of_quotient k A et σ b crossing)
  exact ⟨τ,b,components,crossing,⟨CrossedEquivalence.ofPreservesGauging J
    (recoveryOver_lineator_monoidal e σ h) p⟩⟩

end CatLib.CrossedBraiding
