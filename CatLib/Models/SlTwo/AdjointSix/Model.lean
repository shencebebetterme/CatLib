/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:27:32 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Tensor
public import CatLib.Models.SlTwo.AdjointSix.Hexagon
public import CatLib.Models.SlTwo.Catalog
public import CatLib.Models.SlTwo.EvenClassification
public import CatLib.Models.SlTwo.SixPhase

/-! # Both tensor parameters occur on actual SU(2) even parts

At level six the two non-invertible labels have opposite twists. A
fifth-power automorphism on eighth roots negates the loop parameter.
The two conjugates therefore realize every allowed normal form.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix
open CategoryTheory MonoidalCategory SlTwo SlTwo.SU2 FusionTable FusionCenter Complex
set_option backward.isDefEq.respectTransparency false

/-- Translate the even-weight order into the catalogue order. -/
def reindex (P : RibbonRealization.{1,0,0} ℂ (evenTable_laws 6)) :
    RibbonRealization.{1,0,0} ℂ laws :=
  .ofTable ℂ laws P.C (levelSixEvenLabels.trans P.labels)
    (by
      change (categoryTable ℂ P.labels).restrict levelSixEvenLabels.toEmbedding = _
      rw [P.table_eq]
      exact levelSixEven_table.symm)
    P.ribbon

private theorem reindex_twist (P : RibbonRealization.{1,0,0} ℂ (evenTable_laws 6)) (i : Label) :
    twistScalar ℂ (reindex P).ribbon ((reindex P).labels i) =
      twistScalar ℂ P.ribbon (P.labels (levelSixEvenLabels i)) := rfl

private theorem reindex_conjugate (P : RibbonRealization.{1,0,0} ℂ (evenTable_laws 6))
    (τ : ℂ ≃+* ℂ) : reindex (P.conjugate τ) = (reindex P).conjugate τ := rfl

/-- The standard level-six even part in the catalogue numbering. -/
def standard := reindex (evenStandard 6)

/-- Actual ribbon models in the two Galois forms. -/
def model (σ : ℂ ≃ₐ[ℚ] ℂ) : RibbonRealization.{1,0,0} ℂ laws :=
  reindex (evenModel 6 σ)

variable (σ : ℂ ≃ₐ[ℚ] ℂ)

theorem twist_zero :
    twistScalar ℂ (model σ).ribbon ((model σ).labels 0) = 1 := by
  rw [model,reindex_twist,show levelSixEvenLabels 0 = 0 by decide]
  exact (evenModel_twist σ (ℓ := 6) 0).trans
    ((congrArg σ (SlTwo.twist_zero 6)).trans (map_one σ))

theorem twist_one :
    twistScalar ℂ (model σ).ribbon ((model σ).labels 1) = -1 := by
  rw [model,reindex_twist,show levelSixEvenLabels 1 = 3 by decide]
  exact (evenModel_twist σ (ℓ := 6) 3).trans
    ((congrArg σ Six.t6).trans (by rw [map_neg,map_one]))

theorem twist_two :
    twistScalar ℂ (model σ).ribbon ((model σ).labels 2) = σ I := by
  rw [model,reindex_twist,show levelSixEvenLabels 2 = 1 by decide]
  exact (evenModel_twist σ (ℓ := 6) 1).trans (congrArg σ Six.t2)

theorem twist_three :
    twistScalar ℂ (model σ).ribbon ((model σ).labels 3) = -σ I := by
  rw [model,reindex_twist,show levelSixEvenLabels 3 = 2 by decide]
  exact (evenModel_twist σ (ℓ := 6) 2).trans ((congrArg σ Six.t4).trans (map_neg σ I))

theorem twist_separate :
    twistScalar ℂ (model σ).ribbon ((model σ).labels 2) ≠
      twistScalar ℂ (model σ).ribbon ((model σ).labels 3) := by
  rw [twist_two,twist_three,← map_neg]
  intro h
  exact I_ne_zero (by linear_combination σ.injective h / 2)

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = rule)

theorem parameter_conjugate (h : categoryTable ℂ e = rule) :
    let a := parameter e h
    let g := (conjugate_categoryTable σ.toRingEquiv e).trans h
    letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
    parameter e g = σ a := by
  let := pairing e h 2
  let a := parameter e h
  have w := (loop_two e h).trans (conjugate_smul σ.toRingEquiv (a + 1) (𝟙 (𝟙_ C))).symm
  have k := (conjugate_categoryTable σ.toRingEquiv e).trans h
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  have := FusionCategory.simpleUnit (C := C) ℂ
  have eq := smul_left_injective ℂ (id_nonzero (𝟙_ C)) ((loop_two e k).symm.trans w)
  rw [map_add,map_one] at eq
  exact add_right_cancel eq

private theorem packed (P : RibbonRealization.{1,0,0} ℂ laws) :
    parameter (P.conjugate σ.toRingEquiv).labels (P.conjugate σ.toRingEquiv).table_eq =
      σ (parameter P.labels P.table_eq) :=
  parameter_conjugate σ P.labels P.table_eq

theorem model_parameter :
    parameter (model σ).labels (model σ).table_eq =
      σ (parameter standard.labels standard.table_eq) := by
  rw [model,evenModel,reindex_conjugate]
  exact packed σ standard

include h in
theorem opposite_parameter [b : BraidedCategory C] :
    ∃ τ : ℂ ≃ₐ[ℚ] ℂ, τ (parameter e h) = -parameter e h := by
  obtain ⟨P⟩ := frame e h
  let r := P.coefficient b 2
  have p : r^2 + parameter e h * r + 1 = 0 := (P.crossing h b).1
  have r₄ : r^4 = -1 := by
    linear_combination (r^2 - parameter e h * r + 1) * p + r^2 * quadratic e h
  have r₈ : r^8 = 1 := by rw [show 8 = 4 * 2 by rfl,pow_mul,r₄]; norm_num
  obtain ⟨τ,t⟩ := CyclotomicProjection.power_automorphism (N := 8) (k := 5)
    (by decide) (by decide)
  have m : τ r = -r := by rw [t r r₈,pow_succ,r₄,neg_one_mul]
  have q := congrArg τ p
  simp only [map_add,map_mul,map_pow,m,map_one,map_zero] at q
  have nr : r ≠ 0 := by intro a; rw [a] at r₄; norm_num at r₄
  refine ⟨τ,mul_right_cancel₀ nr ?_⟩
  linear_combination p - q

theorem realized (a : ℂ) (ha : a^2 = 2) :
    ∃ τ : ℂ ≃ₐ[ℚ] ℂ, parameter (model τ).labels (model τ).table_eq = a := by
  obtain h|h := sq_eq_sq_iff_eq_or_eq_neg.mp
    (ha.trans (quadratic standard.labels standard.table_eq).symm)
  · exact ⟨AlgEquiv.refl, (model_parameter _).trans h.symm⟩
  obtain ⟨τ,t⟩ := opposite_parameter standard.labels standard.table_eq
  exact ⟨τ,(model_parameter _).trans (t.trans h.symm)⟩

end CatLib.RankFour.AdjointSix
