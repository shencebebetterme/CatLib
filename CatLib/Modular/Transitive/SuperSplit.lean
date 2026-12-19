/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:23:48 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperSubcategory
public import CatLib.Modular.Transitive.RibbonClassification

/-! # Transitivity and ribbon classification in the split case -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels
set_option backward.isDefEq.respectTransparency false
theorem Action.restricted {A : Sub} (h : Action (A.restrictRibbon r))
    (χ : GrothendieckRing C →+* ℂ) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ j ∈ A, σ (d j) = χ (simpleBasis ℂ j) := by
  let := A.exactInclusion.1
  let := A.exactInclusion.2
  let Q := ModularDimension.pullCharacter A.property.ι χ
  obtain ⟨i,hi⟩ := characters_exhaustive (simpleBasis (C := A.Category) ℂ)
    (hopfLinkCharacter (A.restrictRibbon r))
    (hopfLinkCharacter_injective_of_isModular _ h.modular) rfl Q
  obtain ⟨σ,act⟩ := h.move i
  refine ⟨σ,fun j hj => ?_⟩
  obtain ⟨l,e⟩ := A.simpleEquiv.surjective ⟨j,hj⟩
  rw [← show (A.simpleEquiv l).val = j from congrArg Subtype.val e,← factor_dim,act,
    ← hopf,hi,simpleBasis_apply,simpleBasis_apply,GrothendieckRing.of_iso (A.underlyingRepIso l)]
  unfold Q ModularDimension.pullCharacter
  rw [GrothendieckRing.lift_of]
  rfl

/-- Ng–Wang–Zhang 7.3, with the two factors realized inside C. -/
theorem split_iff (sl : IsSlightlyDegenerate ℂ C) {A : Sub}
    (nd : IsMugerNondegenerate A.Category) (gen : A ⊔ Z = ⊤) :
    SuperAction r ↔ Action (A.restrictRibbon r) := by
  refine ⟨fun h => ⟨(A.restrictRibbon r).isModular_iff_isMugerNondegenerate.mpr nd,
    h.move.subcategory A⟩,fun h => ⟨sl,fun i => ?_⟩⟩
  let B := OddLine.ofCenter sl.some
  let χ := hopfLinkCharacter r i
  obtain ⟨σ,act⟩ := h.restricted χ
  let η := σ.toRingHom.comp (hopfLinkCharacter r u)
  have val (j : L) : η (simpleBasis ℂ j) = σ (d j) := congrArg σ (vacuum r j)
  have unit : ∀ j ∈ A, j ∈ Z → j = u := fun j a b =>
    eq_unit_of_mem_centralizer nd j a ((centralizer_antitone le_top) b)
  have fixed (j : L) (hj : j ∈ Z) : η (simpleBasis ℂ j) = χ (simpleBasis ℂ j) := by
    rw [val,show χ = _ from (rfl : χ = hopfLinkCharacter r i),hopf,sMatrix_swap r,
      r.sMatrix_of_centralizes ℂ j i ((B.center j).mpr ((B.transparent j).mp hj) i.rep)]
    change σ (d j) = d j * d i / d i
    rw [mul_div_cancel_right₀ _ (ribbonSimpleDimension_ne_zero r i)]
    rcases (B.transparent j).mp hj with rfl|rfl
    · rw [ribbonDimension_vacuum,map_one]
    rcases B.sign r with e|e <;> simp [e]
  refine ⟨σ,fun j => (val j).symm.trans ((agree_join η χ unit
    (fun l hl => (val l).trans (act l hl)) fixed j (by rw [gen];trivial)).trans (hopf r i j))⟩

/-- Ng–Wang–Zhang 7.4. The transparent factor carries the inherited twist,
and the remaining factors are Galois forms of even SU(2) categories. -/
theorem split_classification {E : Type*} [Category.{0} E] [BraidedFusionCategory ℂ E]
    [Fintype (SimpleClass E)] {t : RibbonStructure E} (sl : IsSlightlyDegenerate ℂ E)
    {A : ClosedSimpleClasses ℂ E} (nd : IsMugerNondegenerate A.Category)
    (gen : A ⊔ (⊤ : ClosedSimpleClasses ℂ E).centralizer = ⊤) :
    SuperAction t ↔ ∃ s : Set (ClosedSimpleClasses ℂ A.Category), Factorization ⊤ s ∧
      Set.InjOn (factorLevel (A.restrictRibbon t)) s ∧ ∀ P ∈ s, EvenFactor (A.restrictRibbon t) P :=
  (split_iff sl nd gen).trans
    (ribbon_classification ((A.restrictRibbon t).isModular_iff_isMugerNondegenerate.mpr nd))
end CatLib.Transitive
