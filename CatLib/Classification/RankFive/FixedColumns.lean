/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:48:09 +08:00
-/
module

public import CatLib.Classification.RankFive.PrimeUnits
public import CatLib.Classification.RankFive.FixedWeights
public import CatLib.Classification.RankFive.Commutativity
public import CatLib.FusionCategory.Center.MultiplicityFree
public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Center.InductionGram
public import CatLib.FusionCategory.Sphericalization.PositivePivot
import CatLib.FusionCategory.Dimension.ModuleCategory

/-! # The invertible columns of the central restriction matrix at rank five

A nonidentity line fixing every noninvertible has exactly 5−p
overlaps with induction of the unit. The first two indicator bounds
make this overlap multiplicity-free for p = 2, 3 and exclude every
summand of relative dimension 1/p.

See S. Palcoux, hexagon 2611.00986v3, §7.1, p. 14.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Fixed
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5)
local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C
local notation "u" => fusionUnitClass (C := C) ℂ
open FusionCenter FusionCenter.Restriction InducedUnit Finset
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4500

local notation "L" => SimpleClass (Center C)
local notation "A" => inducedUnitSupport (C := C)
local notation "d" => (fun i : I => fusionFPDim ℂ (SimpleClass.rep i))
local notation "D" => fusionGlobalFPDim (C := C) ℂ

variable {p : ℕ} (order : Nat.card (Skeleton C)ˣ = p)
    (fix : ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep → invertibles ℂ C ≤ leftStabilizer ℂ i.rep)

omit [Fintype I] in
private theorem not_self_dual (g : I) (inv : IsTensorInvertible g.rep)
    (ne : g ≠ u) (three : Nat.card (Skeleton C)ˣ = 3) : ¬ Nonempty (g.rep ≅ g.repᘁ) := by
  rintro ⟨e⟩
  obtain ⟨_,_⟩ := inv.pairing_isIso (g.repᘁ : C)
  let a := ((isTensorInvertible_iff_isUnit g.rep).mp inv).unit
  have two : a ^ 2 = 1 := by
    apply Units.ext
    change toSkeleton g.rep ^ 2 = 1
    rw [sq, ← Skeleton.toSkeleton_tensorObj,Skeleton.one_eq]
    exact toSkeleton_eq_toSkeleton_iff.mpr
      ⟨whiskerLeftIso _ e ≪≫ (asIso (η_ g.rep (g.repᘁ : C))).symm⟩
  have one : a = 1 := by
    have eq : a ^ 3 = 1 := by rw [← three]; exact pow_card_eq_one'
    rwa [pow_succ,two,one_mul] at eq
  apply ne
  apply SimpleClass.eq_of_nonempty_rep_iso
  have h : toSkeleton g.rep = toSkeleton (𝟙_ C) := congrArg Units.val one
  exact ⟨(toSkeleton_eq_toSkeleton_iff.mp h).some ≪≫ (fusionUnitClassRepIso ℂ).symm⟩

variable [Fintype (SimpleClass (Center C))] (π : PivotalStructure C)

include rank π

theorem vacuum_entry (b : L) : vacuum b = if b ∈ A then 1 else 0 := by
  have bound := (commutative_iff_multiplicity_free π).mp
    (isMulCommutative_iff.mpr fun x y => (grothendieck_comm rank x y).eq) b
  rw [vacuum_induction] at bound
  have mem : b ∈ A ↔ vacuum b ≠ 0 := by
    simp [inducedUnitSupport,vacuum_induction]
  split_ifs with h
  · exact bound.antisymm (Nat.pos_of_ne_zero (mem.mp h))
  · exact of_not_not (fun v => h (mem.mpr v))

theorem support_card : (A).card = 5 := by
  have eq := vacuum_norm (C := C)
  simp_rw [vacuum_entry rank π] at eq
  simpa [Nat.card_eq_fintype_card,rank] using eq

include order fix in
theorem overlap (g : I) (inv : IsTensorInvertible g.rep) (ne : g ≠ u) :
    ∑ b ∈ A, coeff b g = 5-p := by
  have gram := induction_gram_tensor g u
  change ∑ b : L, coeff b g * vacuum b = _ at gram
  simp_rw [vacuum_entry rank π] at gram
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at gram
  have eq (i : I) :
      Module.finrank ℂ (g.rep ⊗ i.rep ⟶ i.rep ⊗ (u).rep) = if ¬ (P).mem i then 1 else 0 := by
    let e := whiskerLeftIso i.rep (fusionUnitClassRepIso ℂ) ≪≫ ρ_ i.rep
    let := inv.isEquivalence_tensorLeft
    let : Simple (g.rep ⊗ i.rep) := simple_obj (tensorLeft g.rep) i.rep
    rw [(Linear.homCongr ℂ (Iso.refl _) e).finrank_eq,finrank_hom_simple_simple ℂ]
    by_cases hi : (P).mem i
    · let := (show IsTensorInvertible i.rep from hi).isEquivalence_tensorRight
      have no : ¬ Nonempty (g.rep ⊗ i.rep ≅ i.rep) := by
        rintro ⟨z⟩
        apply ne
        exact SimpleClass.eq_of_nonempty_rep_iso ⟨(tensorRight i.rep).preimageIso
          (z ≪≫ (λ_ i.rep).symm ≪≫ whiskerRightIso (fusionUnitClassRepIso ℂ).symm i.rep)⟩
      simp [hi,no]
    · rw [ite_eq_left (show Nonempty (g.rep ⊗ i.rep ≅ i.rep) from (fix i hi inv).2),ite_eq_left hi]
  rw [gram]
  simp_rw [eq]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← Fintype.card_subtype,
    Fintype.card_subtype_compl,rank,pointed_order,order]

variable (hs : π.IsSpherical) (hp : ∀ i : SimpleClass C,
    pivotalDimension ℂ π i.rep = (fusionFPDim ℂ i.rep : ℂ))

include order fix hs hp in
theorem multiplicity (small : p = 2 ∨ p = 3) (g : I)
    (inv : IsTensorInvertible g.rep) (ne : g ≠ u)
    (b : L) (hb : b ∈ A) :
    coeff b g ≤ 1 ∧ ((p : ℝ) * restrictedDimension d b = D → coeff b g = 0) := by
  let r := ribbonCenterOfSpherical ℂ π hs
  let z (b : L) := twistScalar ℂ r b
  let σ : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.refl
  have ht : CenterTwistInducedBy π r.toBraidingTwist := centerBraidingTwist_induced π
  have val (i : I) : σ (pivotalDimension ℂ π i.rep) = (d i : ℂ) := hp i
  have pos (i : I) : 0 ≤ d i := (fusionFPDim_rep_pos ℂ i).le
  have positive (b : L) : 0 < restrictedDimension d b := by
    have eq : restrictedDimension d b = fusionFPDim ℂ b.rep.1 :=
      (fusionFPDim_sum_simples ℂ b.rep.1).symm
    rw [eq]
    apply fusionFPDim_pos_of_nonzero
    intro zero
    apply id_nonzero b.rep
    apply (Center.forget C).map_injective
    rw [Functor.map_zero,(Center.forget C).map_id]
    exact (Limits.IsZero.iff_id_eq_zero _).mp zero
  obtain ⟨_,circ,tot,_⟩ := inducedSimple_real_moments π hs σ val pos g ne
  have mass : (p : ℝ) * ∑ b ∈ A, (coeff b g : ℝ) * restrictedDimension d b ≤
      d g * (∑ j, d j ^ 2) := by
    rcases small with rfl|rfl
    · rw [Nat.cast_ofNat]
      exact inducedUnit_half_mass π hs σ val pos g ne
    · rw [Nat.cast_ofNat]
      exact nonSelfDual_inducedUnit_mass π hs σ val pos g ne (not_self_dual g inv ne order)
  have moment : ∑ b : L, (((coeff b g : ℝ) * restrictedDimension d b : ℝ) : ℂ) * z b = 0 := by
    have e := first_moment π hs r ht g
    rw [ite_eq_right ne] at e
    apply Eq.trans _ e
    apply sum_congr rfl
    intro c _
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,
      ← restrictedDimension_eq π σ val c]
    exact (mul_right_comm _ _ _).trans (congrArg (fun t : ℂ =>
      (coeff c g : ℂ) * z c * t) (centerDimension_eq_pivotalDimension π r ht c.rep).symm)
  rw [← tot] at mass
  have gram := induction_gram_le_rank g inv
  rw [rank] at gram
  have result := overlap_bounds A (fun b => coeff b g) (restrictedDimension d) z small
    positive (overlap rank order fix π g inv ne) gram circ (fun i hi =>
      inducedUnitSupport_twist π r ht i hi) mass moment b hb
  refine ⟨result.1,fun eq => result.2 (eq.trans ?_)⟩
  refine Eq.trans ?_ tot.symm
  rw [fusionGlobalFPDim_eq_sum]
  rw [fusionFPDim_rep_of_invertible ℂ g inv,one_mul]

end CatLib.RankFive.Fixed
