/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:25:41 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorNormalization
public import CatLib.CategoryTheory.Monoidal.SkeletalCocycleFunctor
public import CatLib.Models.GradedVec.Twist.Gauge

/-! # Unit constraints and normalization (EGNO 2.3.9 and 2.6.3)

The corrected formula is `η = ω · δμ`. The comparison from the original
category to the normalized one thus has tensorator `μ⁻¹`. On graded spaces
the statements about identity maps use the ordinary convolution unitors
to identify the source and target.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
universe u

section
variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
    (hω : IsAssociatorCocycle ω)

namespace IsAssociatorCocycle
include hω

/-- EGNO 2.3.9. The triangle in scalar form. -/
theorem unit_factorization (g h : G) : ω g 1 h = ω g 1 1 * ω 1 1 h := by
  rw [← hω.unit_scalars g h, inv_mul_cancel_right]

/-- The unit values in (2.20) are equivalent to (2.21), which also forces
normalization in the two outer slots. -/
theorem normalized_iff_unit_values :
    IsNormalizedAssociator ω ↔ ∀ g, ω g 1 1 = 1 ∧ ω 1 1 g = 1 := by
  refine ⟨fun n g => ⟨n.middle g 1, n.middle 1 g⟩, fun e => hω.normalized_of_middle ?_⟩
  intro g h
  rw [hω.unit_factorization, (e g).1, (e h).2, one_mul]

/-- The prescribed values are compatible at the intersection (1,1).
This witness works without deciding equality in the grading group. -/
theorem exists_normalizing_cochain :
    ∃ μ : G → G → A, (∀ g, μ g 1 = ω g 1 1) ∧ (∀ h, μ 1 h = (ω 1 1 h)⁻¹) := by
  have e : ω 1 1 1 = 1 := by simpa using (hω.unit_scalars 1 1).symm
  exact ⟨fun g h => ω g 1 1 / ω 1 1 h, fun g => by simp [e], fun h => by simp [e]⟩

/-- EGNO 2.6.3, with the erratum on p. 34. Any cochain with the prescribed
boundary values works. In CatLib's source-to-target convention its inverse
is the gauge from the original cocycle to the normalized one. -/
theorem normalized_mul_coboundary (μ : G → G → A)
    (r : ∀ g, μ g 1 = ω g 1 1) (l : ∀ h, μ 1 h = (ω 1 1 h)⁻¹) :
    let η := fun g h i => ω g h i * associatorCoboundary μ g h i
    IsAssociatorCocycle η ∧ IsNormalizedAssociator η ∧ IsAssociatorGauge ω η μ⁻¹ := by
  let η := fun g h i => ω g h i * associatorCoboundary μ g h i
  have coc : IsAssociatorCocycle η := by
    intro a b c d
    dsimp only [η]
    rw [mul_mul_mul_comm, hω a b c d, associatorCoboundary_isCocycle μ a b c d]
    ac_rfl
  refine ⟨coc, coc.normalized_of_middle ?_, ?_⟩
  · intro g h
    dsimp only [η, associatorCoboundary]
    rw [mul_one, one_mul, l, r, hω.unit_factorization]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  · intro g h i
    have inv : associatorCoboundary μ⁻¹ g h i = (associatorCoboundary μ g h i)⁻¹ := by
      simp [associatorCoboundary, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    rw [inv, mul_inv_cancel_right]

end IsAssociatorCocycle

namespace SkeletalCocycle
include hω

/-- On the skeleton the unitors are precisely the identity arrows after
transport along the equalities of degrees. -/
theorem normalized_iff_unitors :
    IsNormalizedAssociator ω ↔ ∀ X : SkeletalCocycle ω hω,
      (λ_ X).hom = eqToHom (λ_ X).hom.eq ∧ (ρ_ X).hom = eqToHom (ρ_ X).hom.eq := by
  rw [hω.normalized_iff_unit_values]
  constructor
  · intro h X
    obtain ⟨r, l⟩ := h X.degree
    constructor <;> apply CategoricalGroupModel.Hom.ext <;> simp [l, r]
  · intro h g
    obtain ⟨l, r⟩ := h ⟨g⟩
    have left := congrArg CategoricalGroupModel.Hom.scalar l
    have right := congrArg CategoricalGroupModel.Hom.scalar r
    simp only [scalar_leftUnitor, scalar_rightUnitor, scalar_eqToHom, inv_eq_one] at left right
    exact ⟨right, left⟩

/-- Normalization can keep all degrees and all arrows fixed. -/
theorem equivalent_normalized :
    ∃ η, ∃ hη : IsAssociatorCocycle η, IsNormalizedAssociator η ∧
      (functor hω hη (MonoidHom.id G)).IsEquivalence ∧
      Nonempty (functor hω hη (MonoidHom.id G)).Monoidal := by
  obtain ⟨η, hη, n, cohom⟩ := hω.exists_normalized
  exact ⟨η, hη, n, (isEquivalence_iff hω hη _).mpr Function.bijective_id,
    (monoidal_iff hω hη _).mpr cohom⟩

end SkeletalCocycle
end

section
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    (hω : IsAssociatorCocycle ω)

namespace GradedVec
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local instance normalizationDiagramMonoidalStruct : MonoidalCategoryStruct (Discrete G ⥤ ModuleCat.{u} k) :=
  (diagramConvolution k G).toMonoidalCategoryStruct

omit [Group G] in
/-- On a homogeneous line a degree-dependent scalar has only one component. -/
theorem gradeScaleIso_line (s : G → kˣ) (g : G) :
    (gradeScaleIso s (line k g).obj).hom = (s g : k) • 𝟙 (line k g).obj := by
  apply NatTrans.ext
  funext ⟨i⟩
  by_cases e : g = i
  · subst i
    rfl
  · apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => @Subsingleton.elim _ (line_off k e) _ _

/-- EGNO 2.3.9. Left unit map on the simple line δ_g. -/
theorem twistLeftUnitor_line (ω : G → G → G → kˣ) (g : G) :
    (twistLeftUnitor ω (line k g).obj).hom =
      (↑((ω 1 1 g)⁻¹) : k) • (λ_ (line k g).obj).hom := by
  simp [twistLeftUnitor, gradeScaleIso_line, Linear.comp_smul]

/-- EGNO 2.3.9. Right unit map on the simple line δ_g. -/
theorem twistRightUnitor_line (ω : G → G → G → kˣ) (g : G) :
    (twistRightUnitor ω (line k g).obj).hom =
      (↑(ω g 1 1) : k) • (ρ_ (line k g).obj).hom := by
  simp [twistRightUnitor, gradeScaleIso_line, Linear.comp_smul]

omit [Group G] in
private theorem scalar_eq_one_of_line {Y : Discrete G ⥤ ModuleCat.{u} k} {g : G}
    (e : Y ≅ (line k g).obj) (r : kˣ) (h : (r : k) • e.hom = e.hom) : r = 1 := by
  have eq := congrArg (e.inv ≫ ·) h
  rw [Linear.comp_smul, e.inv_hom_id] at eq
  apply Units.ext
  apply (line_scalars k g).injective
  rw [Algebra.algebraMap_eq_smul_one, Units.val_one, map_one]
  apply End.ext
  exact ObjectProperty.hom_ext _ eq

include hω in
/-- EGNO 2.3.9. The convolution unitors agree with the untwisted ones on
every finite-dimensional graded space exactly in the normalized case. -/
theorem normalized_iff_unitors :
    IsNormalizedAssociator ω ↔ ∀ X : GradedVec k G,
      (twistLeftUnitor ω X.obj).hom = (λ_ X.obj).hom ∧
      (twistRightUnitor ω X.obj).hom = (ρ_ X.obj).hom := by
  constructor
  · intro n X
    constructor <;> apply NatTrans.ext <;> funext ⟨i⟩ <;> simp [n.middle]
  · intro h
    apply hω.normalized_iff_unit_values.mpr
    intro g
    obtain ⟨l, r⟩ := h (line k g)
    rw [twistLeftUnitor_line] at l
    rw [twistRightUnitor_line] at r
    exact ⟨scalar_eq_one_of_line (ρ_ _) _ r,
      inv_eq_one.mp (scalar_eq_one_of_line (λ_ _) _ l)⟩

include hω in
/-- The same criterion works with arbitrary dimensions and support. -/
theorem normalized_iff_diagram_unitors :
    IsNormalizedAssociator ω ↔ ∀ X : Discrete G ⥤ ModuleCat.{u} k,
      (twistLeftUnitor ω X).hom = (λ_ X).hom ∧ (twistRightUnitor ω X).hom = (ρ_ X).hom := by
  constructor
  · intro n X
    constructor <;> apply NatTrans.ext <;> funext ⟨i⟩ <;> simp [n.middle]
  · exact fun h => (normalized_iff_unitors hω).mpr fun X => h X.obj

end GradedVec

include hω in
/-- EGNO 2.6.3 for the linearized category. There is no finiteness
hypothesis on the grading group. -/
theorem TwistedGradedVec.equivalent_normalized :
    ∃ η : G → G → G → kˣ, ∃ hη : IsAssociatorCocycle η, IsNormalizedAssociator η ∧
      ∃ E : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη,
        Nonempty E.functor.Monoidal ∧ E.functor.Linear k := by
  obtain ⟨η, hη, n, cohom⟩ := hω.exists_normalized
  exact ⟨η, hη, n, TwistedGradedVec.equivalent_of_cohomologous hω hη cohom⟩

end
end CatLib
