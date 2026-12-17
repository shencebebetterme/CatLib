/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:34:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalChargeUniqueness
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Universal grading groups and trivial central invertibles

A character of the universal group twists the central lift of the unit.
If all invertibles in the center are trivial then this kills every character.
In characteristic zero the universal group is therefore perfect. In particular,
it must be trivial if solvable, for instance when its order divides a prime power.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorIdentityAut
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
  (inv : ∀ Z : Center C, IsTensorInvertible Z → Nonempty (Z ≅ 𝟙_ (Center C)))
local notation "U" => semisimpleUniversalGradingGroup k C
include inv

/-- A character whose central lift is the unit must be trivial. -/
theorem grading_character_eq_one_of_center (χ : U →* kˣ) : χ = 1 := by
  let E := characterEquiv k (IsMultifusionCategory.semisimple (C := C) k)
  let s := E.symm χ
  obtain ⟨e⟩ := inv s.centralUnit s.isTensorInvertible_centralUnit
  have h : E.symm χ = 1 :=
    eq_of_centralUnit_iso (k := k) s 1 (e ≪≫ centralUnitOneIso.symm)
  exact E.symm.injective (h.trans (map_one E.symm).symm)

variable [CharZero k]

/-- If the center has no nontrivial invertibles, the universal group is perfect. -/
theorem grading_commutator_eq_top_of_center : commutator U = ⊤ := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let : Finite U := Finite.of_surjective _
    (semisimpleUniversalGrading_faithful k (IsMultifusionCategory.semisimple k))
  let : Finite (Abelianization U) := inferInstanceAs (Finite (U ⧸ commutator U))
  apply top_unique
  intro g _
  rw [← Abelianization.ker_of]
  change Abelianization.of g = 1
  by_contra hg
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ k hg
  apply hχ
  exact DFunLike.congr_fun (grading_character_eq_one_of_center k C inv
    (χ.comp Abelianization.of)) g

/-- A solvable universal group is trivial when the center has no nontrivial invertibles. -/
theorem trivial_grading_of_solvable_of_center [Group.IsSolvable U] : Subsingleton U := by
  by_contra! h
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial U).ne
    (grading_commutator_eq_top_of_center k C inv)

end

/-- A prime-power bound on the order suffices, without knowing the order exactly. -/
theorem trivial_grading_of_center (C : Type*) [Category* C] [FusionCategory ℂ C]
    (p : ℕ) (hp : Nat.Prime p) (n : ℕ)
    (div : Nat.card (semisimpleUniversalGradingGroup ℂ C) ∣ p ^ n)
    (inv : ∀ Z : Center C, IsTensorInvertible Z → Nonempty (Z ≅ 𝟙_ (Center C))) :
    Subsingleton (semisimpleUniversalGradingGroup ℂ C) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Finite (semisimpleUniversalGradingGroup ℂ C) :=
    Nat.finite_of_card_ne_zero (fun h => (pow_ne_zero n hp.ne_zero)
      (Nat.eq_zero_of_zero_dvd (h ▸ div)))
  let := (IsPGroup.of_card_dvd_pow div).isNilpotent
  exact trivial_grading_of_solvable_of_center ℂ C inv

end CatLib
