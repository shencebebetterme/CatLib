module

public import CatLib.FusionCategory.Sphericalization.PivotCharacter
public import CatLib.GroupTheory.TwoHeightAbelianization
public import CatLib.TensorCategory.Pivotal.SphericalTrace

/-! # Pivotal height of a complex fusion category

The height is the two-height of the sign degree after abelianization.
It is intrinsic: it is the least number of squarings annihilating the
slope of some pivot, with infinity when there is no pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- A pivot is spherical precisely when its slope is trivial on simples. -/
theorem isSpherical_iff_slope (p : PivotalStructure C) :
    p.IsSpherical ↔ ∀ i, pivotalSlope ℂ p i = 1 := by
  constructor
  · intro h i
    have e : pivotalDimension ℂ p i.rep = pivotalDimension ℂ p (i.repᘁ : C) :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (h i.rep)
    rw [pivotalSlope, ← e, div_self (show pivotalDimension ℂ p i.rep ≠ 0 from
      simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app i.rep))]
  · intro h X
    have e : (pivotalSlopeAut ℂ p).app X = 𝟙 X := by
      apply hom_ext_from_simple ℂ
      intro i f
      rw [TensorIdentityAut.naturality, pivotalSlopeAut_app, h, one_smul,
        Category.id_comp, Category.comp_id]
    apply (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm.injective
    change pivotalDimension ℂ p X = pivotalDimension ℂ p (Xᘁ : C)
    rw [← pivotalSlopeAut_trace, e, Category.id_comp]
    rfl

/-- The order of the family of ratios on all simple classes. -/
def slopeOrder (p : PivotalStructure C) : ℕ := orderOf (pivotalSlope ℂ p)

theorem slopeOrder_dvd_iff (p : PivotalStructure C) (m : ℕ) :
    slopeOrder p ∣ m ↔ ∀ i, pivotalSlope ℂ p i ^ m = 1 := by
  rw [slopeOrder, orderOf_dvd_iff_pow_eq_one, funext_iff]
  simp only [Pi.pow_apply, Pi.one_apply]

variable (C) [Fintype (SimpleClass C)]

/-- Divisibility by two of the abelianized degree of the sign object. -/
def pivotalHeight : ℕ∞ := twoHeight (signMark C)

/-- The order is positive because every universal degree has finite order. -/
theorem slopeOrder_pos (p : PivotalStructure C) : 0 < slopeOrder p := by
  let H := Abelianization (markedGroup C)
  let : Finite H := abelianization_finite C
  apply orderOf_pos_iff.mpr
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨Nat.card H, Nat.card_pos, orderOf_dvd_iff_pow_eq_one.mp ?_⟩
  change slopeOrder p ∣ Nat.card H
  rw [slopeOrder_dvd_iff, slope_pow_iff]
  intro x
  rw [← map_pow, mul_comm, pow_mul, pow_card_eq_one', one_pow, map_one]

/-- Translate a bound on the order into a bound on the detecting character. -/
theorem exists_slope_pow_iff (m : ℕ) :
    (∃ p : PivotalStructure C, ∀ i, pivotalSlope ℂ p i ^ m = 1) ↔
      ∃ χ : Abelianization (markedGroup C) →* ℂˣ, χ (signMark C) = -1 ∧
        ∀ x, χ x ^ (2 * m) = 1 := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨_, (pivotCharacterEquiv C p).2, (slope_pow_iff C p m).mp h⟩
  · rintro ⟨χ,hχ,h⟩
    obtain ⟨p,e⟩ := (pivotCharacterEquiv C).surjective ⟨χ,hχ⟩
    exact ⟨p, (slope_pow_iff C p m).mpr (by rw [e]; exact h)⟩

/-- Intrinsic characterization, including the case of the empty set of pivots. -/
theorem pivotalHeight_le_iff (r : ℕ) : pivotalHeight C ≤ r ↔
    ∃ p : PivotalStructure C, ∀ i, pivotalSlope ℂ p i ^ (2 ^ r : ℕ) = 1 := by
  rw [pivotalHeight, exists_slope_pow_iff, twoHeight_le_iff_exists_character (signMark_sq C)]

theorem pivotalHeight_isLeast {r : ℕ} (h : pivotalHeight C = r) :
    IsLeast {m : ℕ | 0 < m ∧ ∃ p : PivotalStructure C, ∀ i, pivotalSlope ℂ p i ^ m = 1}
      (2 ^ r) := by
  simp_rw [exists_slope_pow_iff]
  exact twoHeight_isLeast (signMark_sq C) h

/-- At finite height the least order is attained and divides every slope order. -/
theorem pivotalHeight_dvd {r : ℕ} (h : (r : ℕ∞) ≤ pivotalHeight C) (p : PivotalStructure C) :
    2 ^ r ∣ slopeOrder p :=
  twoHeight_dvd_of_detectingCharacter h (pivotCharacterEquiv C p).2
    ((slope_pow_iff C p _).mp ((slopeOrder_dvd_iff p _).mp dvd_rfl))

theorem pivotalHeight_min_order {r : ℕ} (h : pivotalHeight C = r) :
    IsLeast (Set.range (slopeOrder (C := C))) (2 ^ r) := by
  obtain ⟨p,hp⟩ := (pivotalHeight_le_iff C r).mp h.le
  refine ⟨⟨p, Nat.dvd_antisymm ((slopeOrder_dvd_iff _ _).mpr hp)
    (pivotalHeight_dvd C h.ge p)⟩, ?_⟩
  rintro _ ⟨q,rfl⟩
  exact Nat.le_of_dvd (slopeOrder_pos C q) (pivotalHeight_dvd C h.ge q)

theorem pivotalHeight_eq_top_iff : pivotalHeight C = ⊤ ↔ ¬ Nonempty (PivotalStructure C) := by
  constructor
  · rintro h ⟨p⟩
    have e := (twoHeight_eq_top_iff (signMark_sq C)).mp h
    obtain ⟨χ,bad⟩ := pivotCharacterEquiv C p
    rw [e, map_one] at bad
    exact (by norm_num : (1 : ℂ) ≠ -1) (congrArg Units.val bad)
  · intro h
    by_contra hn
    obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp hn
    obtain ⟨p,_⟩ := (pivotalHeight_le_iff C r).mp hr.ge
    exact h ⟨p⟩

theorem pivotalHeight_eq_zero_iff : pivotalHeight C = 0 ↔ AdmitsSphericalStructure C := by
  simpa only [Nat.cast_zero, nonpos_iff_eq_zero, pow_zero, pow_one, AdmitsSphericalStructure,
    isSpherical_iff_slope] using pivotalHeight_le_iff C 0

theorem pivotal_iff_signDegree : AdmitsPivotalStructure C ↔
    signDegree C ∉ commutator (markedGroup C) := by
  rw [← twoHeight_of_eq_top_iff (signDegree_sq C)]
  change Nonempty (PivotalStructure C) ↔ ¬ pivotalHeight C = ⊤
  rw [pivotalHeight_eq_top_iff, not_not]

theorem spherical_iff_signDegree : AdmitsSphericalStructure C ↔
    signDegree C ∉ squareSubgroup (markedGroup C) :=
  (pivotalHeight_eq_zero_iff C).symm.trans (twoHeight_of_eq_zero_iff (signDegree C))

end CatLib
