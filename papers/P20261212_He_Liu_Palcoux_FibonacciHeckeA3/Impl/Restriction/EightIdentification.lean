/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.EightBased
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.EightColumns
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Profiles

/-! # The based ring in the module-rank-eight row

The two simples of dimension φ are self-dual, while the two of dimension
φ² are exchanged by duality. This follows directly from the indicator
functional on the four pivots. The dimension equations then determine
the remaining entries of the multiplication table.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {h : HeckeCenter C}
   {e : Fin 8 ≃ SimpleClass C}
local notation "u" => fusionUnitClass (C := C) ℂ

namespace Eight

private def indicator (i : Fin 8) : ℤ :=
  ∑ r, FourPivot.eight.indicator r * eightColumn i r

theorem duality (hm : h.m = candidate 2 0) (unit : e 0 = u) (dims : Row.r8.Realizes e)
    (cols : ∀ i, i ≠ 0 → h.pivot .eight (e i) = eightColumn i) :
    (fun i => e.symm (fusionDualClass ℂ (e i))) = dual := by
  funext i
  let j := e.symm (fusionDualClass ℂ (e i))
  have ej : e j = fusionDualClass ℂ (e i) := e.apply_symm_apply _
  let := simple_rightDual ℂ (e i).rep
  have iso : (e j).rep ≅ (e i).repᘁ :=
    eqToIso (congrArg SimpleClass.rep ej) ≪≫ SimpleClass.repOfIso ((e i).repᘁ)
  have equal : Row.r8.dim j = Row.r8.dim i :=
    ((dims j).symm.trans (fusionFPDim_iso ℂ iso)).trans
      ((fusionFPDim_dual_rep ℂ (e i)).trans (dims i))
  have eq := GoldenRatio.coeff_nat equal
  have uniq : ∀ a b : Fin 8, Row.r8.a a = Row.r8.a b → Row.r8.b a = Row.r8.b b →
      (b ≠ 0 → (a = b ↔ indicator b ≠ 0)) → a = dual b := by decide +kernel
  refine uniq j i eq.1 eq.2 fun hi => ?_
  have ind : secondIndicator h.p (e i).rep = 0 ↔ indicator i = 0 := by
    rw [h.pivot_indicator .eight hm _ (by rw [← unit]; exact e.injective.ne hi)]
    simp_rw [cols i hi]
    have q : (∑ r, (FourPivot.eight.indicator r : ℂ) * eightColumn i r) = (indicator i : ℂ) := by
      simp [indicator]
    rw [q,Int.cast_eq_zero]
  constructor
  · intro same q
    have f := eqToIso (congrArg SimpleClass.rep (congrArg e same.symm)) ≪≫ iso
    rcases secondIndicator_selfDual h.p (e i).rep f with h1|h1 <;>
      rw [ind.mpr q] at h1 <;> norm_num at h1
  · intro ne
    by_contra hj
    apply ne
    apply ind.mp
    apply secondIndicator_of_not_selfDual
    rintro ⟨f⟩
    exact hj (e.injective ((e j).of_rep.symm.trans
      ((SimpleClass.of_eq_iff.mpr ⟨iso ≪≫ f.symm⟩).trans (e i).of_rep)))

private theorem dimension_rules (t : FusionTable 8) (laws : t.Laws 0 dual)
    (co : t = categoryTable ℂ e) (dims : Row.r8.Realizes e) (i j : Fin 8) :
    t i j 3 + t i j 4 + t i j 5 + 4 * t i j 6 + 8 * t i j 7 = small i j ∧
    t i j 1 + t i j 2 + t i j 5 + 4 * t i j 6 + 4 * t i j 7 = large i j := by
  have d (n : Fin 8) : fusionFPDim ℂ (e n).rep = (alpha n : ℝ) + beta n * φ := dims n
  have eq : fusionFPDim ℂ ((e i).rep ⊗ (e j).rep) =
      (prodA i j : ℝ) + (prodB i j : ℝ) * φ := by
    rw [fusionFPDim_tensor, d, d, prodA, prodB]
    push_cast
    linear_combination (beta i : ℝ) * beta j * Real.goldenRatio_sq
  rw [GoldenRatio.dimension_expansion e alpha beta d] at eq
  have sums := GoldenRatio.coeff_nat eq
  change (∑ k, categoryTable ℂ e i j k * alpha k) = prodA i j ∧
    (∑ k, categoryTable ℂ e i j k * beta k) = prodB i j at sums
  rw [← co] at sums
  simp [Fin.sum_univ_succ, alpha, beta, laws.coeff_unit] at sums
  unfold small large
  omega

theorem identified (hm : h.m = candidate 2 0) (unit : e 0 = u)
    (dims : Row.r8.Realizes e) (cols : ∀ i, i ≠ 0 → h.pivot .eight (e i) = eightColumn i)
    (orient : categoryTable ℂ e 1 2 4 ≤ categoryTable ℂ e 1 2 3) :
    categoryTable ℂ e = based := by
  let := SimpleClass.fintype ℂ C
  have laws := categoryTable_laws ℂ e
  rw [duality hm unit dims cols, ← unit, e.symm_apply_apply] at laws
  have d := dimension_rules (categoryTable ℂ e) laws rfl dims
  exact identify laws (fun i j _ _ => (d i j).1) (fun i j _ _ => (d i j).2) orient

theorem based_of_columns (hm : h.m = candidate 2 0) (unit : e 0 = u)
    (dims : Row.r8.Realizes e) (cols : ∀ i, i ≠ 0 → h.pivot .eight (e i) = eightColumn i) :
    ∃ f : Fin 8 ≃ SimpleClass C, f 0 = u ∧ Row.r8.Realizes f ∧
      categoryTable ℂ f = based ∧ ∀ i, i ≠ 0 → h.pivot .eight (f i) = eightColumn i := by
  rcases le_total (categoryTable ℂ e 1 2 4) (categoryTable ℂ e 1 2 3) with q|q
  · exact ⟨e,unit,dims,identified hm unit dims cols q,cols⟩
  let f := Equiv.swap (3 : Fin 8) 4
  have inv : ∀ i : Fin 8, Row.r8.a (f i) = Row.r8.a i ∧ Row.r8.b (f i) = Row.r8.b i ∧
      (∀ r, eightColumn (f i) r = eightColumn i r) ∧ (f i = 0 ↔ i = 0) := by unfold f; decide
  have d : Row.r8.Realizes (f.trans e) := by
    intro i
    refine (dims (f i)).trans ?_
    simp only [Row.dim, (inv i).1,(inv i).2.1]
  have c (i : Fin 8) (hi : i ≠ 0) : h.pivot .eight ((f.trans e) i) = eightColumn i :=
    (cols (f i) (mt (inv i).2.2.2.mp hi)).trans (funext (inv i).2.2.1)
  exact ⟨f.trans e,unit,d,identified hm unit d c q,c⟩

end Eight

/-- The complete multiplication table of the dual at vacuum vector (2,0). -/
theorem eight_based (h : HeckeCenter C) (hm : h.m = candidate 2 0) :
    ∃ e : Fin 8 ≃ SimpleClass C, e 0 = u ∧ Row.r8.Realizes e ∧
      categoryTable ℂ e = Eight.based ∧ ∀ i, i ≠ 0 → h.pivot .eight (e i) = eightColumn i := by
  obtain ⟨e,unit,dims,cols⟩ := h.eight_columns hm
  exact Eight.based_of_columns hm unit dims cols

end CatLib.MoritaClassification.HeckeCenter
