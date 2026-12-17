/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:15:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionCategory.Grading.PrimePowerTower
public import CatLib.GroupTheory.TwoPrimeSolvable
public import CatLib.FusionRing.Grading.PrimePower

/-! # Cyclic towers from solvable grading groups

Taking inverse images of subgroups under a faithful grading lifts a composition
series of a finite solvable group to a tower of prime cyclic extensions of the
neutral component. This applies in arbitrary characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical

/-- A nontrivial finite solvable group has a quotient of prime order. -/
theorem exists_prime_cyclic_quotient (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] :
    ∃ p : ℕ, p.Prime ∧ ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f := by
  let : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  obtain ⟨g, _, hg⟩ := IsConcreteLE.exists_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial G)
  have nonone : Abelianization.of g ≠ 1 := by
    change g ∉ (Abelianization.of : G →* Abelianization G).ker
    rwa [Abelianization.ker_of]
  let : Nontrivial (Abelianization G) := ⟨_, _, nonone⟩
  obtain ⟨N, maximal, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup (Abelianization G))).resolve_left bot_ne_top
  let D := Abelianization G ⧸ N
  let e := (zmodCyclicMulEquiv (Group.isSimpleGroup_of_isCoatom maximal).isCyclic).symm
  exact ⟨Nat.card D, (Group.isSimpleGroup_of_isCoatom maximal).prime_card,
    e.toMonoidHom.comp ((QuotientGroup.mk' N).comp Abelianization.of),
    e.surjective.comp ((QuotientGroup.mk'_surjective N).comp (QuotientGroup.mk'_surjective (commutator G)))⟩

namespace FusionGrading
variable {k C G : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] [Group G] (d : FusionGrading k C G)

/-- The fusion subcategory consisting of all objects supported in a subgroup of degrees. -/
def subgroupLabels (H : Subgroup G) : ClosedSimpleClasses k C :=
  .ofTensorClosed k (fun i => d.degree i ∈ H) (d.degree_unit ▸ H.one_mem) (by
    intro i j l hi hj coeff
    rw [d.mul_degree i j l ((fusion_coeff_ne_zero_iff k _ _ _).mpr
      (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero coeff)))]
    exact H.mul_mem hi hj)

/-- A cyclic quotient of H grades the subcategory supported on H, with the
subcategory supported on its kernel as neutral component. -/
theorem cyclicExtension_of_quotient (faithful : Function.Surjective d.degree)
    (H : Subgroup G) {n : ℕ} (positive : 0 < n) (f : H →* Multiplicative (ZMod n))
    (surj : Function.Surjective f) :
    IsCyclicFusionExtension (d.subgroupLabels (f.ker.map H.subtype)).property
      (d.subgroupLabels H).property := by
  let degree (i : {i : SimpleClass C // (d.subgroupLabels H).property i.rep}) : H :=
    ⟨d.degree i.val, ((d.subgroupLabels H).simple_rep i.val).mp i.property⟩
  refine ⟨((d.subgroupLabels _).property_le_iff _).mpr (fun _ h => Subgroup.map_subtype_le _ h),
    n, positive, fun i => (f (degree i)).toAdd, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨h, hh⟩ := surj (Multiplicative.ofAdd a)
    obtain ⟨i, hi⟩ := faithful h.val
    let j : {i : SimpleClass C // (d.subgroupLabels H).property i.rep} :=
      ⟨i, ((d.subgroupLabels H).simple_rep i).mpr (show d.degree i ∈ H from hi.symm ▸ h.property)⟩
    exact ⟨j, congrArg Multiplicative.toAdd ((congrArg f (Subtype.ext hi : degree j = h)).trans hh)⟩
  · intro i
    rw [(d.subgroupLabels _).simple_rep]
    change d.degree i.val ∈ f.ker.map H.subtype ↔ _
    constructor
    · rintro ⟨h, hh, eq⟩
      exact congrArg Multiplicative.toAdd ((congrArg f (Subtype.ext eq : h = degree i)).symm.trans hh)
    · intro h
      exact ⟨degree i, congrArg Multiplicative.ofAdd h, rfl⟩
  · rintro i j l occ
    have eq : degree l = degree i * degree j := Subtype.ext
      (d.mul_degree _ _ _ ((fusion_coeff_ne_zero_iff k _ _ _).mpr occ))
    exact congrArg Multiplicative.toAdd ((congrArg f eq).trans (map_mul ..))

/-- A faithful grading by a finite solvable group extends a cyclic tower for
the neutral component to a cyclic tower for the entire category. -/
theorem cyclicallyNilpotent_of_solvable [Finite G] [Group.IsSolvable G]
    (faithful : Function.Surjective d.degree)
    (neutral : CyclicallyNilpotentSubcategory (d.component k C 1)) :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C) := by
  have tower (H : Subgroup G) : CyclicallyNilpotentSubcategory (d.subgroupLabels H).property := by
    induction H using WellFoundedLT.induction with | ind H ih
    rcases eq_or_ne H ⊥ with rfl | h
    · exact neutral
    · let : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr h
      obtain ⟨p, hp, f, surj⟩ := exists_prime_cyclic_quotient H
      let : Fact p.Prime := ⟨hp⟩
      have proper : f.ker < ⊤ := lt_top_iff_ne_top.mpr (by
        intro eq
        obtain ⟨g, hg⟩ := surj (Multiplicative.ofAdd (1 : ZMod p))
        have zero : f g = 1 := show g ∈ f.ker from eq ▸ Subgroup.mem_top g
        exact one_ne_zero (α := ZMod p) (congrArg Multiplicative.toAdd (hg.symm.trans zero)))
      have smaller : f.ker.map H.subtype < H := by
        calc
          _ < (⊤ : Subgroup H).map H.subtype := Subgroup.map_subtype_lt_map_subtype.mpr proper
          _ = H := (Subgroup.map_top H.subtype).trans H.range_subtype
      exact .extension (ih _ smaller) (d.subgroupLabels H).isTensor
        (d.cyclicExtension_of_quotient faithful H hp.pos f surj)
  have top : (d.subgroupLabels ⊤).property = ⊤ := by
    funext X
    exact propext ⟨fun _ => trivial, fun _ i _ => Subgroup.mem_top (d.degree i)⟩
  exact top ▸ tower ⊤

end FusionGrading

/-- The pointed case of EGNO 9.15.9. The tower lives inside the original
category, over every algebraically closed field, including positive characteristic. -/
theorem cyclicallyNilpotent_of_pointed_two_prime_dimension (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] (pointed : IsPointedTensorCategory (C := C))
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (size : fusionGlobalFPDim (C := C) k = ((p ^ a * q ^ b : ℕ) : ℝ)) :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C) := by
  let := SimpleClass.fintype k C
  let G := fusionUniversalGradingGroup k C
  let : Finite G := fusionUniversalGradingGroup_finite k C
  let d := fusionUniversalGrading k C
  have surj := fusionUniversalGrading_faithful k C
  have dvd := (fusionBasedRingData (C := C) k).card_grading_dvd d
    (fusionBasedRingData_isFusion k).2 surj ((fusionGlobalFPDim_eq_basedRing k).symm.trans size)
  let := FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers hp hq G dvd
  apply d.cyclicallyNilpotent_of_solvable surj
  rw [fusionUniversalGrading_neutral, pointed_adjoint_eq_units k pointed, ← tensorSerreClosure_unit k]
  exact .trivial

end CatLib
