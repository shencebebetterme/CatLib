/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:51:03 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericBasis
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericCharacters
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericHighest
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericIntertwiners
public import CatLib.HopfAlgebra.Quantum.HighestWeight.GenericRealization
public import CatLib.HopfAlgebra.Quantum.WeightAbelian

/-! # Ordinary and divided-power type-one modules at a generic parameter

At infinite order restriction is fully faithful. Every dominant simple
lifts by extending the highest-weight representation and recovering its
integral grading from the torus. Complete reducibility on the ordinary
side then gives essential surjectivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule

open CategoryTheory CategoryTheory.Limits MonoidalCategory FiniteTypeOne
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u

section Restriction
variable {k I : Type u} [Field k] {D : Datum k I} (hq : ¬ IsOfFinOrder D.q)

include hq in
/-- Ordinary intertwiners preserve both the grading and all divided powers. -/
theorem restrict_full : (restrict D).Full := by
  let := forget_full_of_generic D hq
  let := FiniteModuleRep.restrict_full k (fromOrdinary D) (fromOrdinary_surjective D hq)
  exact Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso (ordinaryTypeOne D)
    (forget D ⋙ FiniteModuleRep.restrict k (fromOrdinary D)) restrict_typeOne)

variable [Fintype I] (hD : D.IsFiniteType)

/-- Every ordinary dominant simple acquires a compatible integral weight basis. -/
theorem highest_mem_essImage (x : {m : I → ℤ // 0 ≤ m}) :
    (restrict D).essImage (highestObject hq hD x) := by
  let X := highestObject hq hD x
  obtain ⟨ρ, hρ⟩ := exists_highestSimple_action (D.generic_factorial_ne_zero hq) x.val
  let Y : FiniteModuleRep k (Specialized D) :=
    { V := X.obj.V, finite := X.obj.finite, ρ := ρ }
  have hr : ρ.comp (fromOrdinary D) = X.obj.ρ := DFunLike.ext _ _ hρ
  have he : (FiniteModuleRep.restrict k (fromOrdinary D)).obj Y = X.obj := by
    change ({ V := X.obj.V, finite := X.obj.finite, ρ := ρ.comp (fromOrdinary D) } :
      FiniteModuleRep k (U D)) = X.obj
    rw [hr]
  obtain ⟨J, ⟨b⟩⟩ := exists_weightBasis_of_generic hq Y (he.symm ▸ X.property)
  exact ⟨⟨Y, J, b⟩, ⟨(ordinaryTypeOne D).isoMk (eqToIso he)⟩⟩

variable [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
include hq hD h₂

/-- At finite type and infinite order, restriction is a linear equivalence. -/
theorem restrict_isEquivalence : (restrict D).IsEquivalence := by
  let := restrict_full hq
  let := essSurj_of_highestObject hq hD h₂ (restrict D) (highest_mem_essImage hq hD)
  exact {}

/-- The equivalence carries the simple classes to their ordinary highest weights. -/
def simpleClassEquiv : {m : I → ℤ // 0 ≤ m} ≃ SimpleClass (WeightModule D) := by
  letI := restrict_isEquivalence hq hD h₂
  exact (FiniteTypeOne.simpleClassEquiv hq hD h₂).trans
    (SimpleClass.equivOfEquivalence (restrict D).asEquivalence).symm

theorem isSemisimpleCategory : IsSemisimpleCategory (WeightModule D) := by
  let := restrict_full hq
  exact isSemisimpleCategory_of_full hq hD h₂ (restrict D)

/-- Restriction computes the label of a divided-power simple. -/
theorem simpleClassEquiv_symm_eq_iff (X : WeightModule D) [Simple X]
    (x : {m : I → ℤ // 0 ≤ m}) :
    (simpleClassEquiv hq hD h₂).symm (SimpleClass.of X) = x ↔
      Nonempty ((restrict D).obj X ≅ highestObject hq hD x) := by
  let := restrict_full hq
  have hs : ∀ Y, Simple Y → Simple ((restrict D).obj Y) :=
    fun Y _ => simple_obj_of_full hq hD h₂ (restrict D) Y
  have := hs X inferInstance
  change (FiniteTypeOne.simpleClassEquiv hq hD h₂).symm
    (SimpleClass.map (restrict D) hs (SimpleClass.of X)) = x ↔ _
  rw [SimpleClass.map_of, Equiv.symm_apply_eq, FiniteTypeOne.simpleClassEquiv_apply]
  exact SimpleClass.of_eq_iff

/-- The dominant integral weights classify the divided-power simples. -/
theorem classifiedBy_highestWeight :
    ClassifiedBy (isIsomorphicSetoid (ObjectProperty.FullSubcategory
      (Simple : ObjectProperty (WeightModule D))))
      (fun S => ((simpleClassEquiv hq hD h₂).symm (Quotient.mk _ S)).val) (fun x => 0 ≤ x) :=
  ClassifiedBy.ofEquiv (simpleClassEquiv hq hD h₂).symm (fun _ => rfl)

/-- Each simple divided-power module has exactly one ordinary highest weight. -/
theorem existsUnique_highestWeight (X : WeightModule D) [Simple X] :
    ∃! x, Nonempty ((restrict D).obj X ≅ highestObject hq hD x) := by
  simp_rw [← simpleClassEquiv_symm_eq_iff hq hD h₂ X]
  exact existsUnique_eq'

end Restriction

variable {k I : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Fintype I]
  {D : Datum k I} (hq : ¬ IsOfFinOrder D.q) (hD : D.IsFiniteType)

/-- The character ring of finite-dimensional integrally graded modules
over the specialized divided-power algebra. -/
def characterRingEquiv : GrothendieckRing (WeightModule D) ≃+* D.weylInvariants := by
  letI := restrict_isEquivalence hq hD (two_ne_zero : (2 : k) ≠ 0)
  exact (GrothendieckRing.mapEquiv (restrict D)).trans
    (FiniteTypeOne.characterRingEquiv hq hD two_ne_zero)

@[simp] theorem characterRingEquiv_of (X : WeightModule D) :
    (characterRingEquiv hq hD (GrothendieckRing.of X)).val =
      formalCharacter hq ((restrict D).obj X) := by
  let := restrict_isEquivalence hq hD (two_ne_zero : (2 : k) ≠ 0)
  simp [characterRingEquiv]

include hq hD in
/-- Equality of Grothendieck classes detects actual isomorphism. -/
theorem class_eq_iff (X Y : WeightModule D) :
    GrothendieckRing.of X = GrothendieckRing.of Y ↔ Nonempty (X ≅ Y) := by
  constructor
  · intro h
    let := restrict_full hq
    have eq := congrArg (characterRingEquiv hq hD) h
    have e := (formalCharacter_eq_iff hq hD two_ne_zero
        ((restrict D).obj X) ((restrict D).obj Y)).mp (by
      rw [← characterRingEquiv_of hq hD, ← characterRingEquiv_of hq hD, eq])
    exact ⟨(restrict D).preimageIso e.some⟩
  · rintro ⟨e⟩
    exact GrothendieckRing.of_iso e

/-- A single list records the actual simple summands of the tensor product
in the divided-power category and the product of the ordinary characters. -/
theorem tensor_decomposition (X Y : WeightModule D) :
    ∃ (n : ℕ) (T : Fin n → WeightModule D) (z : Fin n → {m : I → ℤ // 0 ≤ m}),
      Nonempty (X ⊗ Y ≅ ⨁ T) ∧ (∀ j, Simple (T j)) ∧
      (∀ j, Nonempty ((restrict D).obj (T j) ≅ highestObject hq hD (z j))) ∧
      formalCharacter hq ((restrict D).obj X) * formalCharacter hq ((restrict D).obj Y) =
        ∑ j, D.weylCharacter (z j).val := by
  let := restrict_full hq
  obtain ⟨n, T, s, ⟨e⟩⟩ := semisimple_of_full hq hD two_ne_zero (restrict D) (X ⊗ Y)
  choose z hz using fun j =>
    (existsUnique_highestWeight hq hD two_ne_zero (T j)).exists
  refine ⟨n, T, z, ⟨e⟩, s, hz, ?_⟩
  have hc (j : Fin n) : formalCharacter hq ((restrict D).obj (T j)) =
      D.weylCharacter (z j).val := by
    rw [← formalCharacter_highestObject hq hD (z j)]
    exact (formalCharacter_eq_iff hq hD two_ne_zero _ _).mpr (hz j)
  have h := congrArg (characterRingEquiv hq hD)
    ((GrothendieckRing.of_iso e).trans (GrothendieckRing.of_biproduct T))
  rw [GrothendieckRing.of_tensor, map_mul, map_sum] at h
  simpa only [map_mul, map_sum, Subring.subtype_apply, characterRingEquiv_of, hc] using
    congrArg D.weylInvariants.subtype h

end CatLib.QuantumGroup.Lusztig.WeightModule
