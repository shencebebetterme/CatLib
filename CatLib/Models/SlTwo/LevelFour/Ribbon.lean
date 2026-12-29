/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:53:18 +08:00
-/
module

public import CatLib.Models.SlTwo.LevelFour.Recognition
public import CatLib.FusionCategory.Braid.RibbonComparison
public import CatLib.FusionCategory.Dimension.GaloisRibbon
public import CatLib.FusionCategory.Finiteness.BraidedClasses
public import CatLib.FusionCategory.Frobenius.ModularPullback
public import CatLib.FusionCategory.MugerRank

/-!
# Ribbon recognition for the metaplectic rank-five rule

Balancing restricts the fundamental twist to a signed cube of the
bracket parameter. Its sign can also be read from the ribbon dimension
and the self-duality loop, and is unchanged on exchanging the spinors.
Every braiding is nondegenerate, so the ribbon categories here are
prime modular.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory FusionCenter TensorCategory ArtinBraid.Kauffman
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {C D : Type*}
    [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    (e : Weight 4 ≃ SimpleClass C) (he : categoryTable ℂ e = table 4)
    (f : Weight 4 ≃ SimpleClass D) (hf : categoryTable ℂ f = table 4)
    (r : RibbonStructure C) (s : RibbonStructure D)

/-- The sign of the twist relative to the bracket normalization. -/
def ribbonSign : ℂ := twistScalar ℂ r (e 1) / bracket e he ^ 3

theorem ribbonSign_sq : ribbonSign e he r ^ 2 = 1 := by
  let := pairing e he
  have h := loop_closure e he
  rw [loop_bracket,Bracket.loop] at h
  exact twist_sign_sq r.toBraidingTwist (id_nonzero (e 1).rep)
    ((bracket_primitive e he).ne_zero (by decide)) h (bracket_crossing e he)
    (twistScalar_smul_id ℂ r _).symm

/-- The spinor dimension is the loop multiplied by the negative twist sign. -/
theorem ribbon_dimension :
    pivotalDimension ℂ r.toBraidingTwist.toPivotal (e 1).rep =
      -(ribbonSign e he r * loop e he) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := pairing e he
  have h := loop_closure e he
  rw [loop_bracket,Bracket.loop] at h
  have cup := cup_braiding ((bracket_primitive e he).ne_zero (by decide)) h (bracket_crossing e he)
  have t := scalar_twist_closure r (e 1).rep (e 1).rep (twistScalar_smul_id ℂ r _).symm
  rw [crossingClosure,← Category.assoc,cup,Linear.smul_comp,loop_closure,smul_smul,smul_smul,
    ribbonTrace_id_eq_pivotalDimension] at t
  rw [← smul_left_injective ℂ (id_nonzero (𝟙_ C)) t,ribbonSign,div_eq_mul_inv]
  ring

/-- The entire ribbon dimension vector follows from the spinor and
the fundamental fusion graph. -/
theorem ribbon_dimensions (i : Weight 4) :
    ribbonSimpleDimension r (e i) = ![1, -(ribbonSign e he r * loop e he), 2,
      -(ribbonSign e he r * loop e he), 1] i := by
  let := SimpleClass.fintype ℂ C
  let p := r.toBraidingTwist.toPivotal
  let d := fun i => pivotalDimension ℂ p (e i).rep
  have h₀ : d 0 = 1 := by
    unfold d
    rw [vacuum_label e he]
    exact (congrArg (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm
      (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have mul (i) : d 1 * d i = ∑ j, (table 4 1 i j : ℂ) * d j := by
    unfold d
    rw [← he,← pivotalDimension_tensor,pivotalDimension_sum_simples,← e.sum_comp]
    rfl
  have h₁ : d 1 ^ 2 = 3 := by
    unfold d p
    rw [ribbon_dimension e he,neg_sq,mul_pow,ribbonSign_sq,loop_sq,one_mul]
  have m : d 1 * d 1 = d 0 + d 2 :=
    (mul 1).trans (fundamental_sum d (by decide) 0 (by decide))
  have n : d 1 * d 2 = d 1 + d 3 :=
    (mul 2).trans (fundamental_sum d (by decide) 1 (by decide))
  rw [← sq,h₁,h₀] at m
  have h₂ : d 2 = 2 := by linear_combination -m
  rw [h₂] at n
  have h₃ : d 3 = d 1 := by linear_combination -n
  have t : d 1 * d 3 = d 2 + d 4 :=
    (mul 3).trans (fundamental_sum d (by decide) 2 (by decide))
  rw [h₃,← sq,h₁,h₂] at t
  have h₄ : d 4 = 1 := by linear_combination -t
  fin_cases i
  · exact h₀
  · exact ribbon_dimension e he r
  · exact h₂
  · exact h₃.trans (ribbon_dimension e he r)
  · exact h₄

include he in
theorem ribbon_dimension_swap :
    pivotalDimension ℂ r.toBraidingTwist.toPivotal (e 3).rep =
      pivotalDimension ℂ r.toBraidingTwist.toPivotal (e 1).rep :=
  (ribbon_dimensions e he r 3).trans (ribbon_dimensions e he r 1).symm

theorem ribbonSign_swap :
    ribbonSign (swap.trans e) (swap_rule e he) r = ribbonSign e he r := by
  have h := ribbon_dimension (swap.trans e) (swap_rule e he) r
  rw [loop_swap e he] at h
  have a := (h.symm.trans (ribbon_dimension_swap e he r)).trans (ribbon_dimension e he r)
  have nz : loop e he ≠ 0 := fun z => by have p := loop_sq e he; rw [z] at p; norm_num at p
  exact mul_right_cancel₀ nz (neg_injective a)

theorem ribbonSign_independent (g : Weight 4 ≃ SimpleClass C) (hg : categoryTable ℂ g = table 4) :
    ribbonSign g hg r = ribbonSign e he r := by
  rcases labels_eq_or_swap e he g hg with rfl|rfl
  · rfl
  · exact ribbonSign_swap e he r

theorem ribbonSign_conjugate (σ : ℂ ≃+* ℂ) :
    let a := ribbonSign e he r
    let t := conjugate_rule e he σ
    letI := FusionCategory.conjugate (C := C) σ
    ribbonSign e t r = a := by
  have h := conjugate_twistScalar r σ (e 1)
  have b := bracket_conjugate e he σ
  have fix : σ (ribbonSign e he r) = ribbonSign e he r := by
    rcases sq_eq_one_iff.mp (ribbonSign_sq e he r) with h|h <;> simp [h]
  refine Eq.trans ?_ fix
  unfold ribbonSign
  exact (congrArg₂ (· / ·) h (congrArg (· ^ 3) b)).trans (by rw [map_div₀,map_pow])

/-- Matching the marked bracket and sign identifies the whole ribbon
structure, respecting every simple label. -/
theorem ribbon_of_matched
    (a : bracket e he = bracket f hf) (b : ribbonSign e he r = ribbonSign f hf s) :
    ∃ E : LinearBraidedEquivalence ℂ C D,
      (∀ i, Nonempty (E.equiv.functor.obj (e i).rep ≅ (f i).rep)) ∧
      ∀ X, E.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.equiv.functor.obj X) := by
  obtain ⟨E,w⟩ := (braided_marked_iff e he f hf).mpr a
  refine ⟨E,w,(RibbonStructure.map_iff_of_levels r s E (w 1).some
    (pieri_of_table e he (by decide) (Iso.refl (e 1).rep)).cover).mpr ?_⟩
  rw [ribbonSign,ribbonSign,a] at b
  exact (div_left_inj' (pow_ne_zero 3 ((bracket_primitive f hf).ne_zero (by decide)))).mp b

/-- A complete invariant of linear ribbon equivalence without a marking. -/
theorem ribbon_iff : IsRibbonEquivalent ℂ r.θ s.θ ↔
    bracket e he ^ 2 = bracket f hf ^ 2 ∧ ribbonSign e he r = ribbonSign f hf s := by
  rw [← RibbonStructure.equivalentOver_iff_isRibbonEquivalent ℂ r s]
  constructor
  · rintro ⟨E,w⟩
    let g := e.trans (SimpleClass.equivOfEquivalence E.equiv)
    have hg := (categoryTable_of_equivalence E.equiv e).trans he
    have u : E.equiv.functor.obj (e 1).rep ≅ (g 1).rep :=
      (SimpleClass.mapRepIso E.equiv.functor _).symm
    have a := map_bracket e he g hg E.equiv.functor u
    have b := (RibbonStructure.map_at_simple_iff r s E u).mp (w _)
    rw [a,square_independent f hf g hg,← ribbonSign_independent f hf s g hg,
      ribbonSign,ribbonSign,a,b]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,b⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with a|a
    · obtain ⟨E,_,w⟩ := ribbon_of_matched e he f hf r s a b
      exact ⟨E,w⟩
    · rw [← bracket_swap] at a
      rw [← ribbonSign_swap f hf s] at b
      obtain ⟨E,_,w⟩ := ribbon_of_matched e he _ (swap_rule f hf) r s a b
      exact ⟨E,w⟩

attribute [local instance] Abelian.hasFiniteBiproducts

include he hf in
private theorem nondegenerate_of_model (h : IsMugerNondegenerate D) : IsMugerNondegenerate C := by
  obtain ⟨σ,E,_⟩ := braided_model e he f hf
  let := FusionCategory.conjugate (C := D) σ
  exact Frobenius.nondegenerate_pullback ℂ E.equiv h

include he in
/-- No braiding realizing this fusion table is degenerate. -/
theorem nondegenerate : IsMugerNondegenerate C := by
  let M := SU2.data 4
  exact nondegenerate_of_model e he M.labels M.categoryTable_eq
    (M.ribbon.isMugerNondegenerate_of_isModular ℂ M.modular)

include he in
theorem prime : letI := BraidedFusionCategory.ofExisting ℂ C
                r.IsPrimeModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ C
  refine RibbonStructure.isPrimeModular_of_prime_rank
    (r.isModular_of_isMugerNondegenerate ℂ (nondegenerate e he)) ?_
  rw [Nat.card_congr e.symm,Nat.card_fin]
  decide

end CatLib.SlTwo.LevelFour
