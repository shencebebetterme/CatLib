/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:36:26 +08:00
-/
module

public import CatLib.Models.GradedHilbert.LinearModel
public import CatLib.FusionCategory.Unitarity.Polar.Semisimple
public import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge
public import CatLib.CategoryTheory.Dagger.Polar.Equivalence
public import CatLib.TensorCategory.Unitary.TensorRepresentatives
public import CatLib.Models.GradedHilbert.UnitaryFusion

/-! # Matrix presentations with the specified unitary structure

The multiplicity functor of a unitary multifusion category can be conjugated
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

end CatLib.GradedHilbert.UnitaryModel

namespace CatLib
open CategoryTheory GradedHilbert TensorCategory
section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear ℂ C] [Linear ℂ D] [MonoidalCategory C] [MonoidalCategory D]

theorem TensorCategory.IsTensorEquivalent.unitaryModel (e : IsTensorEquivalent ℂ C D)
    (h : Nonempty (UnitaryModel C)) : Nonempty (UnitaryModel D) := by
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff ℂ C D).mp e
  exact ⟨h.some.postcompose E⟩

theorem TensorCategory.IsTensorEquivalent.unitaryModel_iff (e : IsTensorEquivalent ℂ C D) :
    Nonempty (UnitaryModel C) ↔ Nonempty (UnitaryModel D) :=
  ⟨e.unitaryModel, e.symm.unitaryModel⟩

end

namespace GradedHilbert.UnitaryModel

/-- An actual unitary tensor equivalence to the original category,
with its given dagger and its original complex linear structure. -/
theorem exists_unitary (C : Type*) [Category* C] [MultifusionCategory ℂ C]
    [CStarCategory C] [UnitaryMonoidalCategory C] :
    ∃ U : UnitaryModel C, letI := U.monoidal; letI := U.strongMonoidal
      CatLib.Unitary.IsUnitary U.equivalence.functor := by
  let := AdmitsMultifusion.ofExisting ℂ C
  let := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  let := IsSemisimpleCStarCategory.of_isCStarCat C
  let := FiniteAbelianCategory.finite_simples (C := C) (k := ℂ)
  obtain ⟨E,add,lin⟩ := Semisimple.exists_hilbert_model C
    (IsMultifusionCategory.semisimple (k := ℂ))
  let n := Nat.card (SimpleClass C)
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

/-- A Hilbert model of any unitary multifusion category. -/
def ofUnitary (C : Type*) [Category* C] [MultifusionCategory ℂ C]
    [CStarCategory C] [UnitaryMonoidalCategory C] : UnitaryModel C :=
  (exists_unitary C).choose

theorem ofUnitary_isUnitary (C : Type*) [Category* C] [MultifusionCategory ℂ C]
    [CStarCategory C] [UnitaryMonoidalCategory C] :
    let U := ofUnitary C
    letI := U.monoidal
    letI := U.strongMonoidal
    CatLib.Unitary.IsUnitary U.equivalence.functor :=
  (exists_unitary C).choose_spec

/-- A tensor equivalence from a unitary multifusion category supplies
a Hilbert presentation in the fixed universes of the matrix model. -/
theorem of_tensor_equivalence {E C : Type*} [Category* E] [MultifusionCategory ℂ E]
    [CStarCategory E] [UnitaryMonoidalCategory E]
    [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    (e : IsTensorEquivalent ℂ E C) : Nonempty (UnitaryModel C) :=
  e.unitaryModel ⟨ofUnitary E⟩

/-- The criterion for multifusion categories includes the zero category
and does not require an indecomposable unit. -/
theorem nonempty_multifusion_iff (C : Type*) [Category* C] [MultifusionCategory ℂ C] :
    Nonempty (UnitaryModel C) ↔ ∃ (D : Type 1) (_ : CategoryTheory.Category.{0} D)
      (_ : MultifusionCategory ℂ D) (_ : CStarCategory D) (_ : UnitaryMonoidalCategory D),
        IsTensorEquivalent ℂ D C := by
  constructor
  · rintro ⟨U⟩
    let := U.multifusionCategory
    let := U.finiteLabel
    exact ⟨GradedHilbert U.Label,_,_,instCStarCategory U.Label,U.unitaryMonoidal,
      (isTensorEquivalent_iff ℂ _ _).mpr ⟨U.equivalence,U.strongMonoidal,U.additive,U.linear⟩⟩
  · rintro ⟨D,_,_,_,_,eq⟩
    exact of_tensor_equivalence eq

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
    exact of_tensor_equivalence eq

end GradedHilbert.UnitaryModel

end CatLib
