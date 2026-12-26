/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:57:29 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.RegularCharacter
public import CatLib.RepresentationTheory.IntegralCharacterRatio
public import CatLib.NumberTheory.PrimeWeightOutside
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable

/-! # Burnside's prime-power conjugacy class theorem -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupCharacter
open CategoryTheory MonoidalCategory
open scoped Classical CatLib.FiniteGroupRepresentations
variable {G : Type} [Group G] [Finite G]
local notation "R" => FDRep ℂ G

omit [Finite G] in
/-- Class cardinality expressed as the centralizer index. -/
theorem card_classMembers [Fintype G] (g : G) :
    (classMembers (ConjClasses.mk g)).card = (Subgroup.centralizer {g}).index := by
  rw [Subgroup.index_centralizer_eq_ncard,Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp only [classMembers, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
    ConjClasses.mk_eq_mk_iff_isConj]
  exact isConj_comm

omit [Finite G] in
private lemma character_unit (g : G) : (𝟙_ R).character g = 1 := by
  change LinearMap.trace ℂ ℂ 1 = 1
  simp

/-- If all elements act trivially on a simple representation, it is the tensor unit. -/
theorem iso_unit_of_trivial_action (X : R) [Simple X] (triv : X.ρ = 1) : Nonempty (X ≅ 𝟙_ R) := by
  classical
  let := Fintype.ofFinite G
  let := invertibleOfNonzero (NeZero.ne (Nat.card G : ℂ))
  let : Simple (𝟙_ R) := FusionCategory.simpleUnit ℂ
  let := FiniteGroupRepresentations.irreducible_of_simple X
  have dn : Representation.character (X.ρ : Representation ℂ G X) 1 ≠ 0 := char_degree_ne_zero _
  have value (g : G) : X.character g = Module.finrank ℂ X := by
    rw [FDRep.character,triv]
    exact LinearMap.trace_one ℂ X
  by_contra h
  have eq := FDRep.char_orthonormal X (𝟙_ R)
  rw [ite_eq_right h] at eq
  simp only [value,character_unit,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,← mul_assoc, inv_mul_cancel₀ (NeZero.ne _),one_mul] at eq
  exact dn (by simpa [Representation.char_one] using eq)

/-- In a finite simple group a nonidentity element in a prime-power size class
forces the group to be abelian. -/
theorem commutative_of_prime_power_class [IsSimpleGroup G] {p n : ℕ} (prime : p.Prime)
    {g : G} (ng : g ≠ 1) (size : (Subgroup.centralizer {g}).index = p ^ n) :
    IsMulCommutative G := by
  let := Fintype.ofFinite G
  let := SimpleClass.fintype ℂ R
  let : Simple (𝟙_ R) := FusionCategory.simpleUnit ℂ
  let u := fusionUnitClass (C := R) ℂ
  let d (i : SimpleClass R) := Module.finrank ℂ i.rep
  let x (i : SimpleClass R) := i.rep.character g
  have du : d u = 1 := by
    have iso := FDRep.isoToLinearEquiv (fusionUnitClassRepIso (C := R) ℂ)
    exact iso.finrank_eq.trans (Module.finrank_self ℂ)
  have xu : x u = 1 := (congrFun (FDRep.char_iso (fusionUnitClassRepIso (C := R) ℂ)) g).trans (character_unit g)
  obtain ⟨i,hi,nd,ne⟩ := exists_prime_to_weight_outside prime.ne_zero prime.not_dvd_one {u} d x
    (fun j => FDRep.isIntegral_character j.rep g) (by simp [du,xu])
    (FiniteGroupRepresentations.regular_character_sum ng)
  let ρ : Representation ℂ G i.rep := i.rep.ρ
  let : ρ.IsIrreducible := FiniteGroupRepresentations.irreducible_of_simple i.rep
  have cp : (d i).Coprime (classMembers (ConjClasses.mk g)).card := by
    rw [card_classMembers,size]
    exact (prime.coprime_iff_not_dvd.mpr nd).symm.pow_right n
  obtain ⟨a,ha⟩ := (character_eq_zero_or_scalar ρ g cp).resolve_left ne
  have nt : ρ.ker ≠ ⊤ := by
    intro h
    obtain ⟨e⟩ := iso_unit_of_trivial_action i.rep (MonoidHom.ker_eq_top_iff.mp h)
    apply hi
    exact Finset.mem_singleton.mpr ((SimpleClass.eq_fusionUnitClass_iff ℂ).mpr ⟨e⟩)
  have inj := ρ.ker_eq_bot_iff.mp ((IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker).resolve_right nt)
  have center : g ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply inj
    simp [map_mul,ha]
  apply Subgroup.center_eq_top_iff.mp
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_left
  intro bot
  exact ng (Subgroup.mem_bot.mp (bot ▸ center))

end CatLib.FiniteGroupCharacter
