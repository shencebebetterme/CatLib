/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:07:24 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurNormalization
public import CatLib.TensorCategory.Condensation.SchurMultiplicity
public import CatLib.FusionCategory.UnitaryCondensation
public import CatLib.TensorCategory.FreeModule.CentralFull
public import CatLib.TensorCategory.Condensation.AlgebraIso
public import CatLib.TensorCategory.Module.RightModuleActionLinear
public import CatLib.TensorCategory.Module.SeparableFunctor
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Unitarity of multiplicity-free condensation

For a connected étale algebra with commutative endomorphism ring we
first change the algebra by an isomorphism, then use dagger modules.
The resulting category is tensor equivalent to all old modules.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category MonObj Limits TensorCategory RightModules
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
universe u v

theorem commMonObj_of_iso {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A B : C} [MonObj A] [IsCommMonObj A] (i : A ≅ B) :
    letI := MonObj.ofIso i
    IsCommMonObj B := by
  let := MonObj.ofIso i
  refine ⟨?_⟩
  rw [MonObj.ofIso_mul,← assoc,← BraidedCategory.braiding_naturality,assoc,
    IsCommMonObj.mul_comm_assoc]

namespace QuantumSchur

variable {D : Type u} [Category.{v} D] [UFC D] [BraidedCategory D]

theorem normalized_modules {B : D} [MonObj B] [IsCommMonObj B] (q : IsNormalizedQSystem B)
    (ub : ∀ X Y : D, IsUnitaryIso (β_ X Y)) (b : Module.finrank ℂ (𝟙_ D ⟶ B) = 1) :
    ∃ (E : Type (max u v)) (_ : Category.{v} E) (_ : UFC E),
      IsTensorEquivalent ℂ E (RightModules B) := by
  let := q.moduleUnitaryFusion ub b
  refine ⟨q.daggerModule.FullSubcategory, inferInstance, inferInstance,
    (isTensorEquivalent_iff ℂ _ _).mpr ⟨q.daggerEquivalence,q.daggerInclusionMonoidal,?_,?_⟩⟩
  · exact inferInstanceAs q.daggerModule.ι.Additive
  · exact inferInstanceAs (q.daggerModule.ι.Linear ℂ)

theorem equivalent_modules (ub : ∀ X Y : D, IsUnitaryIso (β_ X Y))
    {A B : Mon D} [IsCommMonObj A.X] [IsCommMonObj B.X] (i : A ≅ B)
    (q : IsNormalizedQSystem B.X) (b : Module.finrank ℂ (𝟙_ D ⟶ B.X) = 1) :
    ∃ (E : Type (max u v)) (_ : Category.{v} E) (_ : UFC E),
      IsTensorEquivalent ℂ E (RightModules A.X) := by
  obtain ⟨E,c,u,r⟩ := normalized_modules q ub b
  refine ⟨E,c,u,r.trans ((isTensorEquivalent_iff ℂ _ _).mpr ?_)⟩
  exact ⟨restrictIsoEquivalence i, inferInstance,
    { map_add := Monad.Algebra.Hom.ext rfl }, inferInstance⟩

/-- Inside a braided unitary fusion category the multiplicity-free
hypothesis suffices to unitarize the whole category of modules. -/
theorem unitary_modules (ub : ∀ X Y : D, IsUnitaryIso (β_ X Y))
    (A : D) [MonObj A] [IsCommMonObj A] (sep : IsSeparableAlgebraObject A)
    (n : η[A] ≠ 0) (h : Commuting A) :
    ∃ (E : Type (max u v)) (_ : Category.{v} E) (_ : UFC E),
      IsTensorEquivalent ℂ E (RightModules A) := by
  obtain ⟨e,q⟩ := exists_normalized A sep n h
  let B : Mon D := { X := A, mon := MonObj.ofIso e }
  let i : Mon.mk A ≅ B := @Mon.mkIso' D _ _ A A _ (MonObj.ofIso e) e (isMonHom_ofIso e)
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  have s : ScalarUnit D := TensorCategory.bijective_algebraMap_end_of_simple ℂ _
  exact @equivalent_modules D _ _ _ ub (Mon.mk A) B _ (commMonObj_of_iso e) i q
    (connected_of_commuting s h n)

/-- Full functors preserve the commutation of endomorphisms. -/
theorem Commuting.map {C D : Type*} [Category* C] [Category* D] {A : C}
    (h : Commuting A) (F : C ⥤ D) [F.Full] : Commuting (F.obj A) := by
  intro f g
  simpa only [Functor.map_comp,Functor.map_preimage] using
    congrArg F.map (h (F.preimage f) (F.preimage g))

/-- The ambient unitary structure can be given on a braided model.
The tensor equivalence compares the *full* condensation categories. -/
theorem unitary_modules_of_equivalence {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] (F : C ⥤ D) [F.Braided] [F.IsEquivalence] [F.Additive]
    [F.Linear ℂ] (ub : ∀ X Y : D, IsUnitaryIso (β_ X Y)) (A : C) [MonObj A]
    [IsCommMonObj A] (a : IsConnectedEtaleAlgebraObject ℂ A) (h : Commuting A) :
    ∃ (E : Type (max u v)) (_ : Category.{v} E) (_ : UFC E),
      IsTensorEquivalent ℂ E (RightModules A) := by
  let : IsCommMonObj (F.obj A) := (F.mapCommMon.obj (CommMon.mk A)).comm
  have n : η[F.obj A] ≠ 0 := by
    intro z
    apply one_ne_zero_of_finrank_eq_one ℂ a.2
    apply F.map_injective
    rw [F.map_zero]
    apply (cancel_epi (Functor.Monoidal.εIso F).hom).mp
    rw [comp_zero]
    exact z
  obtain ⟨E,c,u,r⟩ := unitary_modules ub (F.obj A) (a.1.2.map F A) n (h.map F)
  refine ⟨E,c,u,r.trans (IsTensorEquivalent.symm ?_)⟩
  exact (isTensorEquivalent_iff ℂ _ _).mpr ⟨(mapAlgebra F A).asEquivalence,
    mapAlgebraMonoidal F A,inferInstanceAs (mapAlgebra F A).Additive,
    inferInstanceAs ((mapAlgebra F A).Linear ℂ)⟩

end QuantumSchur
end CatLib
