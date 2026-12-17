/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Exceptional
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Based
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity

/-! # The exceptional based ring from the central modular data

For the vacuum vector with parameters (2,1), restriction of central simple
number 9 is the largest simple. This gives its centrality. The regular
traces follow from the induction Gram, and the second indicators from
the difference of restriction rows 1 and 5. These facts give all inputs
to the arithmetic identification of the multiplication table.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
local notation "Rib" => ribbonCenterOfSpherical ℂ h.p h.spherical
local notation "S" => sphericalS h.p h.spherical
local notation "u" => fusionUnitClass (C := C) ℂ

/-- The induction Gram against the unit column is the regular trace
of the left multiplication matrix. -/
theorem trace_eq (e : Fin 7 ≃ SimpleClass C) (i : Fin 7) :
    ∑ j, categoryTable ℂ e i j j = ∑ x, coeff (h.e x) (e i) * h.m x := by
  let := SimpleClass.fintype ℂ C
  let := Fintype.ofEquiv (Fin 29) h.e
  refine Eq.trans ?_ (Equiv.sum_comp h.e (fun b => coeff b (e i) * vacuum b)).symm
  refine Eq.trans ?_ (induction_gram_tensor (e i) u).symm
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  let f : (e j).rep ⊗ (u).rep ≅ (e j).rep :=
    (e j).rep ◁ᵢ fusionUnitClassRepIso ℂ ≪≫ ρ_ (e j).rep
  exact (simple_hom_finrank_swap ℂ (e j).rep _).trans
    (Linear.homCongr ℂ (Iso.refl _) f.symm).finrank_eq

/-- The exceptional indicator is the difference of two restriction rows. -/
theorem exceptional_indicator (hm : h.m = candidate 2 1) (i : SimpleClass C) :
    secondIndicator h.p i.rep = (coeff (h.e 1) i : ℂ) - coeff (h.e 5) i := by
  let := SimpleClass.fintype ℂ C
  let := Fintype.ofEquiv (Fin 29) h.e
  apply indicator_of_difference h.p h.spherical Rib (centerBraidingTwist_induced h.p)
  intro b hb
  obtain ⟨x,rfl⟩ := h.e.surjective b
  have ne : candidate 2 1 x ≠ 0 := by rw [← hm]; exact hb
  obtain ⟨k,rfl⟩ := (show ∀ x, candidate 2 1 x ≠ 0 → ∃ k, twistOne k = x by decide) x ne
  rw [← Equiv.sum_comp h.e, ← h.unit]
  change ∑ j, twistScalar ℂ Rib (h.e j) ^ 2 * S (h.e j) (h.e 0) *
    S (h.e j) (h.e (twistOne k)) =
    S (h.e 1) (h.e (twistOne k)) - S (h.e 5) (h.e (twistOne k))
  have zero (j) : S (h.e j) (h.e 0) = (scaledS j 0 : ℂ) / 60 := h.entry j 0
  simp_rw [h.twists, zero, h.entry]
  calc
    _ = (∑ j, (h.z ^ twistExponent j)^2 * scaledS j 0 * scaledS j k) / 3600 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [Restriction.exceptional_indicator_row h.prim h.emb k ne]; ring

namespace Exceptional

variable {h} {e : Fin 7 ≃ SimpleClass C}

private theorem oriented (hm : h.m = candidate 2 1) :
    ∃ e : Fin 7 ≃ SimpleClass C, e 0 = u ∧
      (∀ j i, (coeff (h.e j) (e i) : ℤ) = table j i) ∧
      categoryTable ℂ e 1 2 3 ≤ categoryTable ℂ e 1 2 4 := by
  obtain ⟨e,unit,cols⟩ := h.exceptional_columns hm
  rcases le_total (categoryTable ℂ e 1 2 3) (categoryTable ℂ e 1 2 4) with q|q
  · exact ⟨e,unit,cols,q⟩
  let f := Equiv.swap (3 : Fin 7) 4
  have inv : ∀ i, pivotR (f i) = pivotR i ∧ pivotS (f i) = pivotS i ∧ pivotT (f i) = pivotT i ∧
      (f i = 0 ↔ i = 0) := by unfold f; decide
  refine ⟨f.trans e,unit,fun j i => ?_,q⟩
  rw [Equiv.trans_apply,cols]
  simp only [table, (inv i).1,(inv i).2.1,(inv i).2.2.1,(inv i).2.2.2]

variable (cols : ∀ j i, (coeff (h.e j) (e i) : ℤ) = table j i)
include cols

theorem dims : Row.r2.Realizes e := by
  intro i
  apply mul_left_cancel₀ (by norm_num : (60 : ℝ) ≠ 0)
  rw [← h.restricted_dim, ← table_dims]
  simp_rw [← cols,Int.cast_natCast]
  rfl

theorem largest : Nonempty (h.X 9 ≅ (e 6).rep) := by
  let := SimpleClass.fintype ℂ C
  apply iso_of_simple_multiplicities ℂ
  intro x
  obtain ⟨i,rfl⟩ := e.surjective x
  change coeff (h.e 9) (e i) = _
  rw [e.injective.eq_iff]
  apply Nat.cast_injective (R := ℤ)
  rw [cols]
  have check := (show ∀ i : Fin 7, table 9 i = ((if i = 6 then 1 else 0 : ℕ) : ℤ) by decide) i
  by_cases hi : i = 6
  · rw [ite_eq_left hi] at check ⊢
    exact check
  · rw [ite_eq_right hi] at check ⊢
    exact check

theorem central (i j : Fin 7) :
    categoryTable ℂ e i 6 j = categoryTable ℂ e 6 i j := by
  obtain ⟨q⟩ := largest cols
  let f : (e i).rep ⊗ (e 6).rep ≅ (e 6).rep ⊗ (e i).rep :=
    (e i).rep ◁ᵢ q.symm ≪≫ ((h.e 9).rep.2.β (e i).rep).symm ≪≫ q ▷ᵢ (e i).rep
  exact (Linear.homCongr ℂ (Iso.refl _) f).finrank_eq

theorem regular (hm : h.m = candidate 2 1) (i : Fin 7) :
    ∑ j, categoryTable ℂ e i j j = trace i := by
  have check : ∀ i, ∑ j, table j i * (Exceptional.m j : ℤ) = (trace i : ℤ) := by decide +kernel
  rw [h.trace_eq,hm]
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_sum, Nat.cast_mul, cols]
  exact check i

theorem duality (hm : h.m = candidate 2 1) :
    (fun i => e.symm (fusionDualClass ℂ (e i))) = dual := by
  funext i
  let j := e.symm (fusionDualClass ℂ (e i))
  have ej : e j = fusionDualClass ℂ (e i) := e.apply_symm_apply _
  let := simple_rightDual ℂ (e i).rep
  have iso : (e j).rep ≅ (e i).repᘁ :=
    eqToIso (congrArg SimpleClass.rep ej) ≪≫ SimpleClass.repOfIso ((e i).repᘁ)
  have equal : Row.r2.dim j = Row.r2.dim i :=
    ((dims cols j).symm.trans (fusionFPDim_iso ℂ iso)).trans
      ((fusionFPDim_dual_rep ℂ (e i)).trans (dims cols i))
  have eq := GoldenRatio.coeff_nat equal
  have ind : secondIndicator h.p (e i).rep = 0 ↔ table 1 i = table 5 i := by
    rw [h.exceptional_indicator hm, sub_eq_zero, ← cols, ← cols]
    simp
  have self : j = i ↔ table 1 i ≠ table 5 i := by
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
  have uniq : ∀ a b : Fin 7, Row.r2.a a = Row.r2.a b → Row.r2.b a = Row.r2.b b →
      (a = b ↔ table 1 b ≠ table 5 b) → a = dual b := by decide +kernel
  exact uniq j i eq.1 eq.2 self

omit cols in
private theorem dimension_rules (t : FusionTable 7) (laws : t.Laws 0 dual)
    (co : t = categoryTable ℂ e) (dims : Row.r2.Realizes e) (i j : Fin 7) :
    t i j 1 + t i j 2 + t i j 5 = small i j ∧
    t i j 3 + t i j 4 + t i j 5 + 4 * t i j 6 = large i j := by
  have d (n : Fin 7) : fusionFPDim ℂ (e n).rep = (alpha n : ℝ) + (3 * beta n : ℕ) * φ := by
    have numer : ∀ k : Fin 7, Row.r2.a k = alpha k ∧ Row.r2.b k = 3 * beta k := by decide
    erw [dims n]
    rw [Row.dim,(numer n).1,(numer n).2]
  have eq : fusionFPDim ℂ ((e i).rep ⊗ (e j).rep) =
      (prodA i j : ℝ) + (3 * prodB i j : ℕ) * φ := by
    rw [fusionFPDim_tensor, d, d, prodA, prodB]
    push_cast
    linear_combination 9 * (beta i : ℝ) * beta j * Real.goldenRatio_sq
  rw [GoldenRatio.dimension_expansion e alpha (fun n => 3 * beta n) d] at eq
  have sums := GoldenRatio.coeff_nat eq
  change (∑ k, categoryTable ℂ e i j k * alpha k) = prodA i j ∧
    (∑ k, categoryTable ℂ e i j k * (3 * beta k)) = 3 * prodB i j at sums
  rw [← co] at sums
  simp [Fin.sum_univ_succ, alpha, beta, laws.coeff_unit] at sums
  unfold small large
  omega

theorem identified (hm : h.m = candidate 2 1) (unit : e 0 = u)
    (orient : categoryTable ℂ e 1 2 3 ≤ categoryTable ℂ e 1 2 4) :
    categoryTable ℂ e = based := by
  let := SimpleClass.fintype ℂ C
  have laws := categoryTable_laws ℂ e
  rw [duality cols hm, ← unit, e.symm_apply_apply] at laws
  have d := dimension_rules (categoryTable ℂ e) laws rfl (dims cols)
  refine identify laws (fun i j _ _ => (d i j).1) (fun i j _ _ => (d i j).2)
    ?_ (central cols) orient
  intro i hi
  have q := regular cols hm i
  simp only [Fin.sum_univ_succ, laws.rightUnit, ite_eq_right hi, zero_add,
    ← add_assoc] at q
  exact q

end Exceptional

/-- Identification of the exceptional noncommutative based ring from the
vacuum multiplicities, including the label of the largest central restriction. -/
theorem exceptional_based (hm : h.m = candidate 2 1) :
    ∃ e : Fin 7 ≃ SimpleClass C, e 0 = u ∧ Row.r2.Realizes e ∧
      categoryTable ℂ e = Exceptional.based ∧ Nonempty (h.X 9 ≅ (e 6).rep) := by
  obtain ⟨e,unit,cols,orient⟩ := Exceptional.oriented hm
  exact ⟨e,unit, Exceptional.dims cols, Exceptional.identified cols hm unit orient,
    Exceptional.largest cols⟩

end CatLib.MoritaClassification.HeckeCenter
