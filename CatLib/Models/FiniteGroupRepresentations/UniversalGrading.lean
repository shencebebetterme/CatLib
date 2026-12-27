/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:13:30 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.IdentityAutomorphisms
public import CatLib.FusionCategory.Grading.UniversalCharacter
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Universal degrees and the center of a finite group -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory Category Limits
open scoped Classical FiniteGroupRepresentations
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "U" => fusionUniversalGradingGroup k C
variable [CharZero k]

/-- For braided fusion categories, finite abelian self-duality identifies
the universal group with the group of tensor automorphisms of the identity.
The choice of self-duality is not canonical. -/
theorem universal_aut [BraidedCategory C] : Nonempty (U ≃* TensorIdentityAut C) := by
  let h := fusionUniversalGrading_isUniversal k C
  let : CommGroup U := { (inferInstance : Group U) with
    mul_comm := isMulCommutative_iff.mp h.isMulCommutative }
  let := fusionUniversalGradingGroup_finite k C
  obtain ⟨d⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity U k
  exact ⟨d.symm.trans h.characterEquiv.symm⟩

variable {C} (G : Type u) [Group G] [Finite G]

theorem universal_of_equivalence (e : C ≌ FDRep k G) [e.functor.Monoidal] :
    Nonempty (U ≃* Subgroup.center G) := by
  let := BraidedCategory.ofFullyFaithful e.functor
  obtain ⟨i⟩ := universal_aut k C
  exact ⟨i.trans ((TensorIdentityAut.transportEquiv e).trans (centerEquivAut k G).symm)⟩

/-- Gelaki–Naidu, Lemma 6.2. -/
theorem universal_center [Fintype (SimpleClass (FDRep k G))] :
    Nonempty (fusionUniversalGradingGroup k (FDRep k G) ≃* Subgroup.center G) :=
  universal_of_equivalence k G CategoryTheory.Equivalence.refl

end CatLib.FiniteGroupRepresentations
