/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:50:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SlopeNormalization
public import CatLib.FusionCategory.Grading.CentralUnitExtension

/-! # Rank bounds from the slope grading

In a pivotal fusion category without a spherical structure, every component
of any faithful group grading contains at least two simple classes. The
slope image gives a cyclic grading of order equal to the slope order, so
the total rank is at least twice that order for every pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

namespace FusionGrading
variable {G : Type*} [Group G] (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)
    (p : PivotalStructure C) (ns : ¬ AdmitsSphericalStructure C)
include hf p ns

/-- Every degree contains at least two distinct simple classes. -/
theorem two_le_card_fiber (g : G) : 2 ≤ Nat.card {i // γ.degree i = g} := by
  by_contra! small
  have one : Subsingleton {i // γ.degree i = g} := Finite.card_le_one_iff_subsingleton.mp
    (Nat.le_of_lt_succ small)
  obtain ⟨x,hx⟩ := hf g
  exact ns (γ.spherical_of_singleton p x (fun i hi =>
    congrArg Subtype.val (one.elim ⟨i,hi.trans hx⟩ ⟨x,hx⟩)))

/-- The categorical rank of the full homogeneous component satisfies the
same lower bound as the fiber of simple labels. -/
theorem two_le_rank_component (g : G) : 2 ≤ Nat.card (SimpleClass (γ.Component g)) := by
  rw [Nat.card_congr (γ.componentSimpleEquiv g)]
  exact γ.two_le_card_fiber hf p ns g

/-- Summing the lower bound over all degrees. -/
theorem twice_card_le_rank : 2 * Nat.card G ≤ Nat.card (SimpleClass C) := by
  let := Finite.of_surjective γ.degree hf
  let := Fintype.ofFinite G
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv γ.degree), Nat.card_sigma]
  calc
    _ = ∑ _ : G, 2 := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun g _ => γ.two_le_card_fiber hf p ns g

end FusionGrading

/-- A nonspherical pivot grades the category faithfully by its slope values.
The group of degrees is cyclic of order exactly the slope order. -/
theorem exists_slope_grading (p : PivotalStructure C) (hp : ¬ p.IsSpherical) :
    ∃ H : Subgroup ℂˣ, Finite H ∧ IsCyclic H ∧ Nat.card H = slopeOrder p ∧
      ∃ γ : FusionGrading ℂ C H, γ.IsFaithful ∧
        ∀ i, (γ.degree i).val.val = pivotalSlope ℂ p i := by
  have ne : pivotalSlopeAut ℂ p ≠ 1 := by
    intro e
    apply hp
    apply (isSpherical_iff_slope p).mpr
    simpa only [pow_one] using
      (pivotalSlopeAut_pow_eq_one_iff (k := ℂ) p 1).mp (by rw [pow_one, e])
  obtain ⟨H,fin,_,cyc,γ,hf,scalar⟩ := exists_cyclic_grading ℂ _ ne
  have val (i) : (γ.degree i).val.val = pivotalSlope ℂ p i := by
    rw [scalar, pivotalSlopeAut_scalar]
  refine ⟨H,fin,cyc,?_,γ,hf,val⟩
  have pow (i : SimpleClass C) (m : ℕ) :
      γ.degree i ^ m = 1 ↔ pivotalSlope ℂ p i ^ m = 1 := by
    rw [← val, Subtype.ext_iff, Units.ext_iff]
    change ((γ.degree i).val ^ m).val = 1 ↔ _
    rw [Units.val_pow_eq_pow_val]
  apply Nat.dvd_antisymm
  · obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := H)
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
    obtain ⟨i,rfl⟩ := hf g
    exact orderOf_dvd_of_pow_eq_one ((pow i _).mpr ((slopeOrder_dvd_iff p _).mp dvd_rfl i))
  · exact (slopeOrder_dvd_iff p _).mpr fun i => (pow i _).mp pow_card_eq_one'

/-- The bound holds for every pivot, irrespective of whether it minimizes
the slope order. -/
theorem twice_slopeOrder_le_rank (p : PivotalStructure C) (ns : ¬ AdmitsSphericalStructure C) :
    2 * slopeOrder p ≤ Nat.card (SimpleClass C) := by
  obtain ⟨H,_,_,card,γ,hf,_⟩ := exists_slope_grading p (fun h => ns ⟨p,h⟩)
  rw [← card]
  exact γ.twice_card_le_rank hf p ns

/-- The lower bound at a positive finite pivotal height. -/
theorem rank_lower_of_pivotalHeight {r : ℕ} (hr : 0 < r) (h : pivotalHeight C = r) :
    2 ^ (r+1) ≤ Nat.card (SimpleClass C) := by
  obtain ⟨p,hp⟩ := (pivotalHeight_min_order C h).1
  have ns : ¬ AdmitsSphericalStructure C := fun s =>
    (Nat.cast_pos.mpr hr : 0 < (r : ℕ∞)).ne (h.symm.trans ((pivotalHeight_eq_zero_iff C).mpr s)).symm
  rw [pow_succ', ← hp]
  exact twice_slopeOrder_le_rank p ns

end CatLib
