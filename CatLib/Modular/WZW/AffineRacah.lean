/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:34:44 +08:00
-/
module

public import CatLib.Modular.WZW.KacWalton
public import Mathlib.Algebra.BigOperators.Finprod
import CatLib.Modular.WZW.CharacterGrading
import Mathlib.Algebra.FiniteSupport.Basic

/-! # The affine Weyl sum for WZW fusion

The affine Weyl group is indexed by the linear Weyl element and the
coroot translation. For fixed linear part and fixed target there is
at most one translation. This proves finiteness of the support before
the sum is identified with the finite form of Kac–Walton.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Linear part and translation of an affine Weyl element, before scaling
the translation by the shifted level. -/
abbrev DynkinType.AffineIndex (t : DynkinType) :=
  t.WeylGroup × (t.rootPairing ℝ).corootSpan ℤ

/-- In the coroot-space realization the simple roots have Dynkin
coordinates given by the rows of the Cartan matrix. This is the lattice
of translations before scaling in the prime-to-lacing regime. -/
def DynkinType.rootTranslations (t : DynkinType) : Submodule ℤ (Fin t.rank → ℝ) :=
  Submodule.span ℤ (Set.range fun i => (t.dynkinCoordinates.symm (t.cartan i)).val)

namespace Weight
variable {t : DynkinType} {k : ℕ} (a b c : Weight t k)
local notation "K" => t.level a.val + t.level b.val
local notation "κ" => (t.shiftedLevel k : ℝ)
local notation "ρ" => (t.weylVector : Fin t.rank → ℝ)

variable (L : Submodule ℤ (Fin t.rank → ℝ)) (m : ℝ)

/-- The dot action on a dominant weight, with periods in `m L`. -/
def periodDot (p : t.WeylGroup × L) : Fin t.rank → ℝ :=
  p.1.val c.shifted + m • p.2.val - ρ

/-- The dot action on an alcove label, with periods in `κ Q∨`. -/
def affineDot (p : t.AffineIndex) : Fin t.rank → ℝ :=
  c.periodDot ((t.rootPairing ℝ).corootSpan ℤ) κ p

/-- Extend the classical multiplicity by zero outside its dominant support. -/
def classicalMultiplicityAt (z : Fin t.rank → ℝ) : ℕ :=
  ∑ d : Weight t (K), if d.shifted.val = z + ρ then a.classicalMultiplicity b d.val else 0

theorem classicalMultiplicityAt_shift (d : Fin t.rank → ℕ) :
    a.classicalMultiplicityAt b ((t.shiftWeight d).val - ρ) = a.classicalMultiplicity b d := by
  have he (x : Weight t (K)) : x.shifted.val = (t.shiftWeight d).val ↔ x.val = d := by
    constructor
    · intro h
      have eq : x.shifted = t.shiftWeight d := Subtype.ext h
      funext i
      have hx := congrArg (fun z => t.dynkinCoordinates z i) eq
      simp only [coordinates_shifted, DynkinType.shiftWeight, Equiv.apply_symm_apply] at hx
      omega
    · intro h
      rw [← h, DynkinType.shiftWeight_val]
  simp only [classicalMultiplicityAt, sub_add_cancel, he]
  by_cases hd : t.level d ≤ K
  · let y : Weight t (K) := ⟨d,hd⟩
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _), ite_eq_left rfl]
    exact fun x _ hx => ite_eq_right fun e => hx (Subtype.ext e)
  · have hz : a.classicalMultiplicity b d = 0 := by
      by_contra hn
      obtain ⟨x,rfl⟩ := a.classicalMultiplicity_support b hn
      exact hd x.property
    rw [hz]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right fun e : x.val = d => hd (e ▸ x.property)

private def term (p : t.WeylGroup × L) (d : Weight t (K)) (w : t.WeylGroup) : ℤ :=
  if p.1 = w ∧ p.2.val = m⁻¹ • (d.shifted.val - w.val c.shifted)
  then t.weylSign w * (a.classicalMultiplicity b d.val : ℤ) else 0

private theorem affine_term (hk : m ≠ 0) (p : t.WeylGroup × L) :
    t.weylSign p.1 * (a.classicalMultiplicityAt b (c.periodDot L m p) : ℤ) =
      ∑ d : Weight t (K), ∑ w, a.term b c L m p d w := by
  simp only [classicalMultiplicityAt, periodDot, sub_add_cancel, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _)]
  · have h : p.2.val = m⁻¹ • (d.shifted.val - p.1.val c.shifted) ↔
        d.shifted.val = p.1.val c.shifted + m • p.2.val := by
      rw [eq_inv_smul_iff₀ hk, eq_sub_iff_add_eq', eq_comm]
    simp only [term, true_and, h, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  · exact fun w _ hw => ite_eq_right fun e => hw e.1.symm

private theorem term_support (d : Weight t (K)) (w : t.WeylGroup) :
    Function.HasFiniteSupport (fun p => a.term b c L m p d w) := by
  apply Set.Subsingleton.finite
  intro p hp q hq
  have hit (r : t.WeylGroup × L) (hr : a.term b c L m r d w ≠ 0) :
      r.1 = w ∧ r.2.val = m⁻¹ • (d.shifted.val - w.val c.shifted) := by
    by_contra hn
    exact hr (ite_eq_right hn)
  exact Prod.ext ((hit p hp).1.trans (hit q hq).1.symm)
    (Subtype.ext ((hit p hp).2.trans (hit q hq).2.symm))

private theorem term_sum (d : Weight t (K)) (w : t.WeylGroup) :
    ∑ᶠ p, a.term b c L m p d w =
      (a.classicalMultiplicity b d.val : ℤ) *
        (if m⁻¹ • (d.shifted.val - w.val c.shifted) ∈ L then t.weylSign w else 0) := by
  by_cases h : m⁻¹ • (d.shifted.val - w.val c.shifted) ∈ L
  · let q : t.WeylGroup × L := ⟨w, ⟨_,h⟩⟩
    rw [finsum_eq_single _ q, ite_eq_left h, term, ite_eq_left ⟨rfl,rfl⟩, mul_comm]
    exact fun p hp => ite_eq_right fun e => hp (Prod.ext e.1 (Subtype.ext e.2))
  · rw [ite_eq_right h, mul_zero]
    apply finsum_eq_zero_of_forall_eq_zero
    intro p
    refine ite_eq_right fun e => h ?_
    rw [← e.2]
    exact p.2.property

/-- Finiteness needs no alcove constraint, and works for either lattice. -/
theorem periodRacah_finite (hm : m ≠ 0) :
    (Function.support fun p : t.WeylGroup × L =>
      t.weylSign p.1 * (a.classicalMultiplicityAt b (c.periodDot L m p) : ℤ)).Finite := by
  simp_rw [a.affine_term b c L m hm]
  exact Function.HasFiniteSupport.sum (fun d =>
    Function.HasFiniteSupport.sum (a.term_support b c L m d) Finset.univ) Finset.univ

/-- The translation sum reduces to the lattice membership test. -/
theorem periodRacah_sum (hm : m ≠ 0) :
    (∑ᶠ p : t.WeylGroup × L,
      t.weylSign p.1 * (a.classicalMultiplicityAt b (c.periodDot L m p) : ℤ)) =
    ∑ d : Weight t (K), (a.classicalMultiplicity b d.val : ℤ) *
      ∑ w : t.WeylGroup, if m⁻¹ • (d.shifted.val - w.val c.shifted) ∈ L then
        t.weylSign w else 0 := by
  simp_rw [a.affine_term b c L m hm]
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [finsum_sum_comm _ _ (fun w _ => a.term_support b c L m d w)]
    simp only [term_sum, ← Finset.mul_sum]
  · exact fun d _ => Function.HasFiniteSupport.sum (a.term_support b c L m d) Finset.univ

/-- Finiteness for periods in `ℓ Q`, as used for odd orders prime to
the lacing number. This is the support assertion only. -/
theorem rootRacah_finite (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (Function.support fun p : t.WeylGroup × t.rootTranslations =>
      t.weylSign p.1 *
        (a.classicalMultiplicityAt b (c.periodDot t.rootTranslations ℓ p) : ℤ)).Finite :=
  a.periodRacah_finite b c _ _ (by exact_mod_cast hℓ.ne')

/-- Only finitely many affine Weyl elements contribute to this coefficient. -/
theorem affineRacah_finite :
    (Function.support fun p : t.AffineIndex =>
      t.weylSign p.1 * (a.classicalMultiplicityAt b (c.affineDot p) : ℤ)).Finite :=
  a.periodRacah_finite b c _ _ (by exact_mod_cast (t.shiftedLevel_pos k).ne')

/-- The unrestricted alternating sum over the affine Weyl group. -/
theorem kacWalton_finsum :
    t.verlinde k a b c =
      ((∑ᶠ p : t.AffineIndex,
        t.weylSign p.1 * (a.classicalMultiplicityAt b (c.affineDot p) : ℤ) : ℤ) : ℂ) := by
  unfold affineDot
  rw [a.periodRacah_sum b c _ _ (by exact_mod_cast (t.shiftedLevel_pos k).ne'), a.kacWalton b c]
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum,
    apply_ite Int.cast, DynkinType.cast_weylSign, Int.cast_zero]
  rfl

end Weight

/-- The root lattice is stable under the finite Weyl group. -/
theorem DynkinType.rootTranslations_stable (t : DynkinType) (w : t.WeylGroup)
    {x : Fin t.rank → ℝ} (hx : x ∈ t.rootTranslations) : w.val x ∈ t.rootTranslations := by
  let p : (Fin t.rank → ℤ) →+ ((Fin t.rank → ℝ) ⧸ t.rootTranslations) :=
    AddMonoidHom.mk' (fun y => Submodule.Quotient.mk (t.dynkinCoordinates.symm y).val)
      (by intro y z; rw [t.lattice_add, Submodule.coe_add]; rfl)
  have hp (i : Fin t.rank) : p (t.cartan i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self _))
  unfold DynkinType.rootTranslations at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    let u := t.dynkinCoordinates.symm (t.cartan i)
    have e := DynkinType.grading_onLattice (t := t) p hp w u
    rw [show t.dynkinCoordinates u = t.cartan i from Equiv.apply_symm_apply _ _, hp] at e
    change Submodule.Quotient.mk
      (t.dynkinCoordinates.symm (t.dynkinCoordinates (t.onLattice w u))).val = _ at e
    rw [Equiv.symm_apply_apply] at e
    exact (Submodule.Quotient.mk_eq_zero _).mp e
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ n hx

namespace Weight
variable {t : DynkinType} {k : ℕ} (a b c : Weight t k)
open LieTheory.Affine

/-- Coefficient at the residue of `c + ρ` in the periodic weight sum.
No division by a Weyl denominator is made at a root of unity. -/
def periodCoefficient (L : Submodule ℤ (Fin t.rank → ℝ)) (m : ℝ) :
    (t.levelForm.lattice →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun x =>
    if m⁻¹ • (x.val - c.shifted.val) ∈ L then 1 else 0

private theorem periodCoefficient_alternant (L : Submodule ℤ (Fin t.rank → ℝ)) (m : ℝ)
    (hL : ∀ w : t.WeylGroup, ∀ {x}, x ∈ L → w.val x ∈ L) {j : ℕ} (d : Weight t j) :
    c.periodCoefficient L m (t.translatedSum 0 d.shifted) =
      ∑ w : t.WeylGroup, if m⁻¹ • (d.shifted.val - w.val c.shifted) ∈ L then
        sign (t.rootPairing ℝ) w else 0 := by
  rw [DynkinType.translatedSum, map_sum]
  refine Fintype.sum_equiv (Equiv.inv t.WeylGroup) _ _ fun w => ?_
  have h : (m⁻¹ • (w.val d.shifted - c.shifted.val) ∈ L) ↔
      (m⁻¹ • (d.shifted.val - w⁻¹.val c.shifted) ∈ L) := by
    constructor
    · intro hx
      have e := hL w⁻¹ hx
      rw [map_smul, map_sub, show w⁻¹.val (w.val d.shifted) = d.shifted.val from
        w.val.symm_apply_apply _] at e
      exact e
    · intro hx
      have e := hL w hx
      rw [map_smul, map_sub, show w.val (w⁻¹.val c.shifted) = c.shifted.val from
        w.val.apply_symm_apply _] at e
      exact e
  rw [periodCoefficient, Finsupp.linearCombination_single, zero_add, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  exact if_congr h (weylSign_inv _ _).symm rfl

/-- The affine alternating sum for periods in the root lattice is the
coefficient of the product numerator in the periodic weight algebra.
This identity holds at every positive period, independently of whether
a categorical realization at this parameter has been constructed. -/
theorem rootRacah_coefficient (ℓ : ℕ) (hℓ : 0 < ℓ) :
    c.periodCoefficient t.rootTranslations ℓ (a.tensorNumerator b) =
      ((∑ᶠ p : t.WeylGroup × t.rootTranslations,
        t.weylSign p.1 * (a.classicalMultiplicityAt b
          (c.periodDot t.rootTranslations ℓ p) : ℤ) : ℤ) : ℂ) := by
  rw [a.periodRacah_sum b c _ _ (by exact_mod_cast hℓ.ne'),
    a.tensorNumerator_expansion b, map_sum]
  simp only [map_smul, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
    apply_ite Int.cast, DynkinType.cast_weylSign, Int.cast_zero, cast_classicalMultiplicity,
    c.periodCoefficient_alternant _ _ t.rootTranslations_stable]

end Weight
end CatLib.WZW
