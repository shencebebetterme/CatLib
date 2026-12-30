/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:36:26 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.HilbertModel
public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
public import CatLib.CategoryTheory.Dagger.Polar.Equivalence
public import CatLib.TensorCategory.Unitary.TensorRepresentatives
public import CatLib.Models.GradedHilbert.UnitaryFusion

/-! # Matrix presentations with the specified unitary structure

The multiplicity functor of a unitary fusion category can be conjugated
to a dagger functor. A dagger quasi-inverse and unitary representatives
of tensor products then make the resulting equivalence unitary monoidal.
The construction works in arbitrary source universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedHilbert.UnitaryModel
open CategoryTheory CatLib.TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear ℂ C] [Linear ℂ D] [MonoidalCategory C] [MonoidalCategory D]

/-- Keep the Hilbert spaces, adjoints and tensor product, and change
the target of the presentation by a linear tensor equivalence. -/
def postcompose (U : UnitaryModel C) (E : C ≌ D)
    [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal] : UnitaryModel D := by
  let := U.additive
  let := U.linear
  let := U.monoidal
  let := U.strongMonoidal
  exact {
    Label := U.Label
    finiteLabel := U.finiteLabel
    monoidal := U.monoidal
    equivalence := U.equivalence.trans E
    additive := inferInstanceAs (U.equivalence.functor ⋙ E.functor).Additive
    linear := inferInstanceAs ((U.equivalence.functor ⋙ E.functor).Linear ℂ)
    strongMonoidal := inferInstanceAs (U.equivalence.functor ⋙ E.functor).Monoidal
    tensor_dagger := U.tensor_dagger
    associator_dagger := U.associator_dagger
    leftUnitor_dagger := U.leftUnitor_dagger
    rightUnitor_dagger := U.rightUnitor_dagger }

end

/-- An actual unitary tensor equivalence to the original category,
with its given dagger and its original complex linear structure. -/
theorem exists_unitary (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    ∃ U : UnitaryModel C, letI := U.monoidal; letI := U.strongMonoidal
      CatLib.Unitary.IsUnitary U.equivalence.functor := by
  let := AdmitsFusion.ofExisting ℂ C
  let := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  let := IsSemisimpleCStarCategory.of_isCStarCat C
  obtain ⟨n,E,add,lin⟩ := FusionCategory.exists_hilbert_model C
  obtain ⟨F,i,d⟩ := CStarCategory.SemisimpleDagger.model E.functor
    (IsSemisimpleCStarCategory.semisimpleDagger C)
  let := Functor.isEquivalence_of_iso i
  let := Functor.additive_of_iso i
  let := Functor.linear_of_iso ℂ i
  obtain ⟨G,u,v,e,_,_,tri⟩ := CStarCategory.dagger_equivalence F d
  let a : C ≌ GradedHilbert (Fin n) := ⟨F,G,u,v,tri⟩
  let : a.functor.Additive := inferInstanceAs F.Additive
  let : a.functor.Linear ℂ := inferInstanceAs (F.Linear ℂ)
  let : G.IsEquivalence := CategoryTheory.Equivalence.isEquivalence_inverse a
  obtain ⟨m,s,unitary,h⟩ := (CatLib.Unitary.unitaryEssSurj G).exists_monoidal e
  exact ⟨{
    Label := Fin n
    finiteLabel := inferInstance
    monoidal := m
    equivalence := a.symm
    additive := CategoryTheory.Equivalence.inverse_additive a
    linear := CategoryTheory.Equivalence.inverseLinear ℂ a
    strongMonoidal := s
    tensor_dagger := unitary.tensor_dagger
    associator_dagger := unitary.associator_unitary
    leftUnitor_dagger := unitary.leftUnitor_unitary
    rightUnitor_dagger := unitary.rightUnitor_unitary },h⟩

/-- A Hilbert model of any unitary fusion category. -/
def ofUnitary (C : Type*) [Category* C] [UnitaryFusionCategory C] : UnitaryModel C :=
  (exists_unitary C).choose

theorem ofUnitary_isUnitary (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    CatLib.Unitary.IsUnitary (ofUnitary C).tensorEquivalence.functor :=
  (exists_unitary C).choose_spec

/-- Admitting a unitary fusion representative and admitting a graded
Hilbert presentation are equivalent properties of a fusion category. -/
theorem nonempty_iff (C : Type*) [Category* C] [FusionCategory ℂ C] :
    Nonempty (UnitaryModel C) ↔ ∃ (D : Type 1) (_ : CategoryTheory.Category.{0} D)
      (_ : UnitaryFusionCategory D), IsTensorEquivalent ℂ D C := by
  constructor
  · rintro ⟨U⟩
    exact ⟨U.Category,_,_,(isTensorEquivalent_iff ℂ _ _).mpr
      ⟨U.tensorEquivalence,inferInstance,inferInstance,inferInstance⟩⟩
  · rintro ⟨D,_,_,eq⟩
    obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp eq
    exact ⟨(ofUnitary D).postcompose E⟩

end CatLib.GradedHilbert.UnitaryModel
