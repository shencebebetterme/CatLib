/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Dimension
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Four

/-! # Categorical pivot columns for the duals of ranks eight and twenty-four

All four columns are computed from actual central restrictions. The only
input concerning the module is the vacuum vector in the common center.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (h : HeckeCenter C)
    (d : FourPivot) (hm : h.m = d.m)
local notation "rib" => ribbonCenterOfSpherical ℂ h.p h.spherical
local notation "S" => sphericalS h.p h.spherical
local notation "u" => fusionUnitClass (C := C) ℂ

/-- The eight pivot columns, with a zero placeholder for the tensor unit. -/
def eightColumn : Fin 8 → Fin 4 → ℕ :=
  ![![0,0,0,0], ![0,0,1,0], ![0,0,1,0], ![0,1,1,0],
    ![0,1,1,0], ![0,1,2,0], ![0,1,2,3], ![1,0,3,4]]

/-- Restriction of a central pivot label to a given simple. -/
def pivot (i : SimpleClass C) (r : Fin 4) : ℕ := coeff (h.e (d.label r)) i

include hm in
theorem pivot_gram (r s : Fin 4) [Fintype (SimpleClass C)] :
    ∑ i ∈ Finset.univ.erase u, h.pivot d i r * h.pivot d i s = d.gram r s := by
  apply Nat.cast_injective (R := ℝ)
  have q := h.residual (d.label r) (d.label s)
  rw [hm, d.pivot_gram, nonunitHomRank_eq] at q
  exact q

include hm in
theorem pivot_span (j : Fin 29) (i : SimpleClass C) (hi : i ≠ u) :
    (coeff (h.e j) i : ℤ) = ∑ r, d.V r j * h.pivot d i r := by
  let := SimpleClass.fintype ℂ C
  let := Fintype.ofEquiv (Fin 29) h.e
  let δ (x : Fin 29) (l : SimpleClass (Center C)) : ℂ := if h.e x = l then 1 else 0
  let w := fun l => δ j l - (d.base j * δ 0 l + ∑ r, d.V r j * δ (d.label r) l)
  have aux (f : SimpleClass (Center C) → ℂ) : ∑ l, w l * f l =
      f (h.e j) - (d.base j * f (h.e 0) + ∑ r, d.V r j * f (h.e (d.label r))) := by
    simp [w, δ, Fin.sum_univ_four, sub_mul, add_mul, ite_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have q : ∑ l, w l * (coeff l i : ℂ) = 0 := by
    apply column_relation h.p h.spherical rib (centerBraidingTwist_induced h.p)
    intro l hl
    rw [aux (fun b => centerNormalizedS h.p rib b l), sub_eq_zero]
    obtain ⟨x,rfl⟩ := h.e.surjective l
    have ne : d.m x ≠ 0 := hm ▸ (show h.m x ≠ 0 from hl)
    obtain ⟨k, rfl⟩ :=
      (show ∀ y, d.m y ≠ 0 → ∃ k, twistOne k = y by cases d <;> decide) x ne
    change S (h.e j) (h.e (twistOne k)) = d.base j * S (h.e 0) (h.e (twistOne k)) +
      ∑ r, d.V r j * S (h.e (d.label r)) (h.e (twistOne k))
    simp only [h.entry, d.relation j k ne, Fin.sum_univ_four, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  have zero : coeff (h.e 0) i = 0 := by
    rw [h.unit]
    let e := (Center.forget C).mapIso (fusionUnitClassRepIso ℂ) ≪≫
      (fusionUnitClassRepIso ℂ).symm
    exact (Linear.homCongr ℂ (Iso.refl i.rep) e).finrank_eq.trans
      (by rw [simpleClass_hom_finrank, ite_eq_right hi])
  rw [aux (fun l => (coeff l i : ℂ)), sub_eq_zero, zero, Nat.cast_zero, mul_zero, zero_add] at q
  unfold pivot
  exact_mod_cast q

include hm in
theorem pivot_inequality (i : SimpleClass C) (hi : i ≠ u) :
    h.pivot d i 1 ≤ h.pivot d i 2 + h.pivot d i 3 := by
  have row : d.V 0 2 = 0 ∧ d.V 1 2 = -1 ∧ d.V 2 2 = 1 ∧ d.V 3 2 = 1 := by
    cases d <;> decide
  have q := h.pivot_span d hm 2 i hi
  rw [Fin.sum_univ_four, row.1, row.2.1, row.2.2.1, row.2.2.2] at q
  omega

include hm in
theorem pivot_dim (i : SimpleClass C) (hi : i ≠ u) :
    fusionFPDim ℂ i.rep = ∑ r, (d.a r + d.b r * φ) * h.pivot d i r := by
  have q := h.restricted_dim i
  have col (j : Fin 29) :
      (coeff (h.e j) i : ℝ) = ∑ r, (d.V r j : ℝ) * h.pivot d i r := by
    exact_mod_cast h.pivot_span d hm j i hi
  simp_rw [col, Finset.mul_sum, ← mul_assoc] at q
  rw [Finset.sum_comm] at q
  simp_rw [← Finset.sum_mul, d.dim_entry, mul_assoc (60 : ℝ), ← Finset.mul_sum] at q
  exact (mul_left_cancel₀ (by norm_num : (60 : ℝ) ≠ 0) q).symm

include hm in
theorem pivot_indicator (i : SimpleClass C) (hi : i ≠ u) :
    secondIndicator h.p i.rep = ∑ r, (d.indicator r : ℂ) * h.pivot d i r := by
  let := SimpleClass.fintype ℂ C
  let := Fintype.ofEquiv (Fin 29) h.e
  have q := FusionCenter.Restriction.indicator h.p h.spherical rib (centerBraidingTwist_induced h.p) i
  rw [← h.e.sum_comp, ← h.unit] at q
  change ∑ j, twistScalar ℂ rib (h.e j)^2 * S (h.e j) (h.e 0) * coeff (h.e j) i =
    secondIndicator h.p i.rep at q
  have col (j : Fin 29) :
      (coeff (h.e j) i : ℂ) = ∑ r, (d.V r j : ℂ) * h.pivot d i r := by
    exact_mod_cast h.pivot_span d hm j i hi
  have first (j : Fin 29) : S (h.e j) (h.e 0) = (scaledS j 0 : ℂ) / 60 := h.entry j 0
  simp_rw [h.twists, first, col, ← mul_div_assoc, div_mul_eq_mul_div,
    Finset.mul_sum, ← mul_assoc] at q
  rw [← Finset.sum_div, Finset.sum_comm] at q
  simp_rw [← Finset.sum_mul, d.indicator_entry h.prim h.emb,
    mul_assoc (60 : ℂ), ← Finset.mul_sum] at q
  rw [mul_div_cancel_left₀ _ (by norm_num : (60 : ℂ) ≠ 0)] at q
  exact q.symm

end CatLib.MoritaClassification.HeckeCenter
