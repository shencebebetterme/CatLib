/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:17:20 +08:00
-/
module

public import CatLib.FusionCategory.Grading.UniversalImage
public import CatLib.FusionCategory.Grading.UnitWeight
import CatLib.FusionCategory.Grading.InducedDivisibility
import CatLib.FusionCategory.Dimension.Dominant

/-!
# The adjoint subcategories of a dominant tensor functor

The adjoint subcategory need not be preserved by a dominant tensor
functor. Its FP dimension nevertheless cannot increase, and a strict
decrease is by a factor of at least two. Equality forces preservation
of the adjoint subcategory. In the linear case it also forces an equivalence
of the adjoint subcategories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] FusionGrading.neutralFusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]

local notation "u" => fusionUniversalGrading k D
local notation "v" => fusionUniversalGrading k C
local notation "V" => fusionUniversalGradingGroup k C
local notation "A" => FusionGrading.Component (u) 1
local notation "B" => FusionGrading.Component (v) 1

/-- The ratio between the neutral and adjoint dimensions is the order
of the kernel of the canonical degree homomorphism. -/
theorem FusionGrading.neutral_eq_card_ker_mul (γ : FusionGrading k C G) :
    fusionGlobalFPDim (C := γ.Component 1) k =
      Nat.card (γ.lift _).ker * fusionGlobalFPDim (C := B) k := by
  let := fusionUniversalGradingGroup_finite k C
  let := Fintype.ofFinite (V)
  have eq := (v).faithful_iff_fpDim.mp (fusionUniversalGrading_faithful k C)
  have card : Nat.card (V) = Nat.card γ.support * Nat.card (γ.lift _).ker :=
    (Subgroup.card_ker_mul_card_range (γ.lift _)).symm.trans (mul_comm _ _)
  rw [← Nat.card_eq_fintype_card,← (v).globalFPDim_neutral_eq,
    γ.globalFPDim_eq_card_support_mul,card,Nat.cast_mul,mul_assoc] at eq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') eq

namespace IsDominant
variable (k) {F : D ⥤ C} [F.Additive] [F.Monoidal] (dom : IsDominant F)
local notation "I" => fusionGlobalFPDim (C := A) k / fusionGlobalFPDim (C := B) k
local notation "L" => MonoidHom.ker (PositiveBasis.Grading.lift _ (imageGrading k dom))

/-- The kernel of the homomorphism to the image grading group
measures the obstruction to preserving the adjoint subcategory. -/
theorem liftsUniversal_iff_card_one :
    (v).LiftsDegrees F ↔ Nat.card (L) = 1 := by
  rw [dom.liftsUniversal_iff_injective k, ← MonoidHom.ker_eq_bot_iff,
    ← Subgroup.card_eq_one]

/-- The factorization of the adjoint index into the change in neutral
support and the index of the neutral restriction. -/
theorem adjoint_index :
    (I) = Nat.card (L) * (u).homWeight F 1 (𝟙_ C) := by
  let := fusionUniversalGradingGroup_finite k C
  have e : fusionGlobalFPDim (C := A) k /
      fusionGlobalFPDim (C := (dom.imageGrading k).Component 1) k =
      (u).homWeight F 1 (𝟙_ C) := (u).inducedNeutral_index F dom
  rw [← e, (dom.imageGrading k).neutral_eq_card_ker_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

include dom in
/-- The adjoint index is always an algebraic integer. -/
theorem adjoint_index_isIntegral : IsIntegral ℤ (I) := by
  rw [dom.adjoint_index k]
  exact (isIntegral_natCast _).mul ((u).homWeight_isIntegral F 1 (𝟙_ C))

/-- For a natural-number adjoint index, the obstruction order divides
that index. -/
theorem imageGrading_kernel_dvd {n : ℕ} (e : (I) = n) :
    Nat.card (L) ∣ n := by
  let := fusionUniversalGradingGroup_finite k C
  apply dvd_of_integral_natCast_div (K := ℝ) Nat.card_pos.ne'
  rw [← e,dom.adjoint_index k,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact (u).homWeight_isIntegral F 1 (𝟙_ C)

include dom in
/-- Coprimality with the target universal group forces preservation of
the adjoint subcategory and hence functoriality for every grading. -/
theorem liftsUniversal_of_coprime {n : ℕ} (e : (I) = n)
    (cop : n.Coprime (Nat.card V)) : (v).LiftsDegrees F := by
  rw [dom.liftsUniversal_iff_card_one k]
  have dvd := Nat.dvd_gcd (dom.imageGrading_kernel_dvd k e) (Subgroup.card_subgroup_dvd_card (L))
  rwa [cop.gcd_eq_one, Nat.dvd_one] at dvd

include dom in
theorem one_le_adjoint_index : 1 ≤ (I) := by
  let := fusionUniversalGradingGroup_finite k C
  rw [dom.adjoint_index k]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.card_pos (α := (L)))
    ((u).one_le_homWeight_unit F)

include dom in
theorem adjoint_index_gap : (I) = 1 ∨ 2 ≤ (I) := by
  let := fusionUniversalGradingGroup_finite k C
  have p : 0 < Nat.card (L) := Nat.card_pos
  rw [dom.adjoint_index k]
  rcases (u).homWeight_unit_gap F with e|e
  · rw [e,mul_one]
    exact_mod_cast (show Nat.card (L) = 1 ∨ 2 ≤ Nat.card (L) by omega)
  · right
    exact e.trans (le_mul_of_one_le_left ((u).homWeight_nonneg F 1 _) (by exact_mod_cast p))

include dom in
/-- Equality identifies the two independent conditions, preservation of
the adjoint subcategory and uniqueness of the neutral unit lift. -/
theorem adjoint_dim_eq_iff_weight :
    fusionGlobalFPDim (C := A) k = fusionGlobalFPDim (C := B) k ↔
      (v).LiftsDegrees F ∧ (u).homWeight F 1 (𝟙_ C) = 1 := by
  let := fusionUniversalGradingGroup_finite k C
  have p : 1 ≤ (Nat.card (L) : ℝ) := by exact_mod_cast Nat.card_pos (α := (L))
  have q := (u).one_le_homWeight_unit F
  rw [← div_eq_one_iff_eq (zero_lt_one.trans_le (one_le_fusionGlobalFPDim k (B))).ne',
    dom.adjoint_index k, dom.liftsUniversal_iff_card_one k]
  constructor
  · intro h
    have e : (Nat.card (L) : ℝ) = 1 :=
      le_antisymm ((le_mul_of_one_le_right (by positivity) q).trans_eq h) p
    exact ⟨by exact_mod_cast e,by simpa only [e,one_mul] using h⟩
  · rintro ⟨a,b⟩
    rw [a,Nat.cast_one,b,one_mul]

include dom in
/-- Equality can be tested on the simple objects of the source. -/
theorem adjoint_dim_eq_iff :
    fusionGlobalFPDim (C := A) k = fusionGlobalFPDim (C := B) k ↔
      (v).LiftsDegrees F ∧ ∀ i : SimpleClass D, adjointSubcategory ⊤ i.rep →
        (∃ f : F.obj i.rep ⟶ 𝟙_ C, f ≠ 0) → i = fusionUnitClass k := by
  rw [dom.adjoint_dim_eq_iff_weight k,← fusionUniversalGrading_neutral k D]
  simp only [FusionGrading.component_simple_rep, (u).homWeight_unit_eq_one_iff F]

/-- The restriction to the two adjoint subcategories is defined once
the target universal grading lifts. -/
abbrev adjointRestriction (F : D ⥤ C) [F.Additive] [F.Monoidal]
    (l : (v).LiftsDegrees F) : (A) ⥤ (B) :=
  (u).restrictComponent (v) F (g := 1) (h := 1) fun X hx =>
    ((v).liftsDegrees_iff_adjoint F).mp l X ((congrFun (fusionUniversalGrading_neutral k D) X).mp hx)

include dom in
theorem adjointRestriction_dominant (l : (v).LiftsDegrees F) :
    IsDominant (adjointRestriction k F l) := by
  apply ((u).dominant_restrictComponent_iff (v) F _).mpr
  rw [fusionUniversalGrading_neutral k D, fusionUniversalGrading_neutral k C]
  exact ((dom.liftsUniversal_iff_adjointImage_eq k).mp l).symm

include dom in
/-- The strict bound forces the original functor to restrict to a tensor
equivalence without any initial condition on the adjoint subcategories. -/
theorem adjoint_index_lt_two_iff [F.Linear k] :
    (I) < 2 ↔ ∃ l : (v).LiftsDegrees F, (adjointRestriction k F l).IsEquivalence := by
  have p := (zero_lt_one.trans_le (one_le_fusionGlobalFPDim k (B))).ne'
  constructor
  · intro h
    have eq := (div_eq_one_iff_eq p).mp ((dom.adjoint_index_gap k).resolve_right h.not_ge)
    let l := ((dom.adjoint_dim_eq_iff k).mp eq).1
    exact ⟨l,(isEquivalence_iff_globalFPDim_of_dominant k _
      (dom.adjointRestriction_dominant k l)).mpr eq⟩
  · rintro ⟨l,e⟩
    have eq := (isEquivalence_iff_globalFPDim_of_dominant k _
      (dom.adjointRestriction_dominant k l)).mp e
    rw [(div_eq_one_iff_eq p).mpr eq]
    norm_num

end IsDominant
end CatLib
