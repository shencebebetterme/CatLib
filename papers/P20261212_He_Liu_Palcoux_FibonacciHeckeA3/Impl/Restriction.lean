/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.ModuleRanks
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction.Indicator

/-! # From modular data to categorical restrictions

Given a spherical base category with the seven indicated normalized S
columns and all twist scalars in its center, we use the actual forgetful
functor. In particular no matrix of restrictions, Frobenius–Schur
indicators or rank of the base category is supplied.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] centerRigid

variable {D : Type*} [Category* D] [FusionCategory ℂ D]

attribute [local instance] fusionCategory_center

/-- The canonical normalization of S for the given spherical pivot. -/
def sphericalS (p : PivotalStructure D) (hs : p.IsSpherical) :
    Matrix (SimpleClass (Center D)) (SimpleClass (Center D)) ℂ :=
  let := SimpleClass.fintype ℂ D
  centerNormalizedS p (ribbonCenterOfSpherical ℂ p hs)

/-- The part of the modular data needed for the restriction argument.
The numbering, normalized S entries and twists concern the simple
objects of the actual Drinfeld center. -/
structure HeckeCenter (D : Type*) [Category* D] [FusionCategory ℂ D] where
  p : PivotalStructure D
  spherical : p.IsSpherical
  e : Fin 29 ≃ SimpleClass (Center D)
  unit : e 0 = fusionUnitClass ℂ
  z : ℂ
  prim : IsPrimitiveRoot z 60
  emb : (φ : ℂ) = 1 + z^12 + z^48
  entries : ∀ i j, 60 * sphericalS p spherical (e i) (e (twistOne j)) = scaledS i j
  twists : ∀ i, twistScalar ℂ (ribbonCenterOfSpherical ℂ p spherical) (e i) = z ^ twistExponent i

namespace HeckeCenter
open FusionCenter.Restriction

variable (h : HeckeCenter D)

/-- The restrictions of the numbered central simples. -/
def X (i : Fin 29) : D := (h.e i).rep.1

/-- Multiplicities of the induced unit in the center basis. -/
def m (i : Fin 29) : ℕ := vacuum (h.e i)

local notation "R" => ribbonCenterOfSpherical ℂ (HeckeCenter.p h) (HeckeCenter.spherical h)
local notation "S" => sphericalS (HeckeCenter.p h) (HeckeCenter.spherical h)

theorem fixed : IsFixed h.m := by
  let := SimpleClass.fintype ℂ D
  let := Fintype.ofEquiv (Fin 29) h.e
  apply isFixed_of_ST (by rw [m, h.unit, vacuum_unit]) (fun i j => S (h.e i) (h.e j))
    h.entries h.prim
  · intro i
    exact (Equiv.sum_comp h.e (fun k => S (h.e i) k * vacuum k)).trans
      (s_fixed h.p h.spherical R (centerBraidingTwist_induced h.p) (h.e i))
  · intro i
    rw [← h.twists]
    exact twist_fixed h.p R (centerBraidingTwist_induced h.p) (h.e i)

theorem rank : Nat.card (SimpleClass D) = dualRank h.m := by
  let := SimpleClass.fintype ℂ D
  let := Fintype.ofEquiv (Fin 29) h.e
  exact ((Equiv.sum_comp h.e (fun b => vacuum b * vacuum b)).trans vacuum_norm).symm

theorem dominant (i : SimpleClass D) : ∃ j, 0 < Module.finrank ℂ (i.rep ⟶ h.X j) := by
  let := SimpleClass.fintype ℂ D
  let := Fintype.ofEquiv (Fin 29) h.e
  obtain ⟨b, hb⟩ := FusionCenter.Restriction.dominant i
  obtain ⟨j,rfl⟩ := h.e.surjective b
  exact ⟨j,hb⟩

private theorem support (b : SimpleClass (Center D)) (hb : vacuum b ≠ 0) :
    ∃ k : Fin 7, h.e (twistOne k) = b := by
  obtain ⟨j,rfl⟩ := h.e.surjective b
  have incl : ∀ i, twistExponent i = 0 → ∃ k : Fin 7, twistOne k = i := by decide
  obtain ⟨k,rfl⟩ := incl j (by by_contra hne; exact hb (h.fixed.support j hne))
  exact ⟨k,rfl⟩

theorem entry (i : Fin 29) (j : Fin 7) :
    S (h.e i) (h.e (twistOne j)) = (scaledS i j : ℂ) / 60 :=
  (eq_div_iff (by norm_num : (60 : ℂ) ≠ 0)).mpr ((mul_comm _ _).trans (h.entries i j))

/-- Each restriction is self-dual since all supported columns are real. -/
theorem selfDual (i : Fin 29) : Nonempty (h.X i ≅ (h.X i)ᘁ) := by
  let := SimpleClass.fintype ℂ D
  let := Fintype.ofEquiv (Fin 29) h.e
  apply selfDual_of_real h.p h.spherical R (centerBraidingTwist_induced h.p) (h.e i)
  intro b hb
  obtain ⟨k, rfl⟩ := h.support b hb
  change conj (S (h.e i) (h.e (twistOne k))) = S (h.e i) (h.e (twistOne k))
  rw [h.entry, map_div₀, Complex.conj_ofReal, map_ofNat]


private theorem support_sum [Fintype (SimpleClass (Center D))] (f : SimpleClass (Center D) → ℂ) (hf : ∀ b, vacuum b = 0 → f b = 0) :
    ∑ b, f b = ∑ k : Fin 7, f (h.e (twistOne k)) := by
  have inj : Function.Injective twistOne := by
    change ∀ ⦃i j : Fin 7⦄, twistOne i = twistOne j → i = j
    decide
  symm
  refine (Finset.sum_image (f := f) (h.e.injective.comp inj).injOn).symm.trans ?_
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  apply hf
  by_contra hn
  obtain ⟨k, rfl⟩ := h.support b hn
  exact hb (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)

/-- The residual Gram matrix, evaluated directly on the restricted objects. -/
theorem residual (i j : Fin 29) :
    (nonunitHomRank (h.X i) (h.X j) : ℝ) = residualGram h.m i j := by
  let := SimpleClass.fintype ℂ D
  let := Fintype.ofEquiv (Fin 29) h.e
  apply Complex.ofReal_injective
  rw [nonunitHomRank_eq]
  change ((↑(∑ a ∈ Finset.univ.erase (fusionUnitClass ℂ),
    coeff (h.e i) a * coeff (h.e j) a) : ℝ) : ℂ) = _
  have q := spectrum h.p h.spherical R (centerBraidingTwist_induced h.p) (h.e i) (h.e j)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (fusionUnitClass ℂ))] at q
  rw [Complex.ofReal_natCast, Nat.cast_sum]
  simp only [Nat.cast_mul]
  rw [eq_sub_iff_add_eq.mpr q, residualGram]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_ofNat, Complex.ofReal_natCast]
  refine congrArg₂ (· - ·) ?_ rfl
  rw [h.support_sum _ (fun b hb => by simp [hb]), Finset.sum_div, ← h.unit]
  apply Finset.sum_congr rfl
  intro k _
  change conj (S (h.e i) (h.e (twistOne k))) * S (h.e j) (h.e (twistOne k)) /
    S (h.e 0) (h.e (twistOne k)) * h.m (twistOne k) = _
  rw [h.entry, h.entry, h.entry, map_div₀, Complex.conj_ofReal, map_ofNat, div_div_eq_mul_div]
  ring


/-- In the rank-six case every second indicator is a difference of two
categorical multiplicities. -/
theorem indicator (hm : h.m = candidate 0 3) (i : SimpleClass D) :
    secondIndicator h.p i.rep = (coeff (h.e 4) i : ℂ) - coeff (h.e 0) i := by
  let := SimpleClass.fintype ℂ D
  let := Fintype.ofEquiv (Fin 29) h.e
  apply indicator_of_difference h.p h.spherical R (centerBraidingTwist_induced h.p)
  intro b hb
  obtain ⟨k, rfl⟩ := h.support b hb
  have hk : candidate 0 3 (twistOne k) ≠ 0 := by rw [← hm]; exact hb
  rw [← Equiv.sum_comp h.e, ← h.unit]
  change ∑ j, twistScalar ℂ R (h.e j) ^ 2 * S (h.e j) (h.e 0) *
    S (h.e j) (h.e (twistOne k)) =
    S (h.e 4) (h.e (twistOne k)) - S (h.e 0) (h.e (twistOne k))
  have zero (j) : S (h.e j) (h.e 0) = (scaledS j 0 : ℂ) / 60 := h.entry j 0
  simp_rw [h.twists, zero, h.entry]
  calc
    _ = (∑ j, (h.z ^ twistExponent j)^2 * scaledS j 0 * scaledS j k) / 3600 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [Restriction.indicator_row h.prim h.emb k hk]; ring

theorem nonunit_indicator (hm : h.m = candidate 0 3) (i : SimpleClass D)
    (hi : i ≠ fusionUnitClass ℂ) :
    secondIndicator h.p i.rep = (Module.finrank ℂ (i.rep ⟶ h.X 4) : ℂ) := by
  have zero : coeff (h.e 0) i = 0 := by
    rw [h.unit]
    let q := (Center.forget D).mapIso (fusionUnitClassRepIso ℂ) ≪≫
      (fusionUnitClassRepIso ℂ).symm
    exact (Linear.homCongr ℂ (Iso.refl i.rep) q).finrank_eq.trans
      (by rw [simpleClass_hom_finrank, ite_eq_right hi])
  rw [h.indicator hm i, zero, Nat.cast_zero, sub_zero]
  rfl


/-- Rank six cannot occur as the overlap with the regular Hecke vector.
This uses only the modular data of the spherical base. -/
theorem heckeRank_ne_six : heckeRank h.m ≠ 6 := by
  intro six
  have hm : h.m = candidate 0 3 := heckeRank_injective h.fixed
    (candidate_fixed (by decide) (by decide)) (six.trans (rank_table 2).1.symm)
  have diag := h.rank
  rw [hm] at diag
  let := SimpleClass.fintype ℂ D
  have card : Fintype.card (SimpleClass D) = 15 :=
    Nat.card_eq_fintype_card.symm.trans (diag.trans (rank_table 2).2.1)
  have gram := h.residual
  rw [hm] at gram
  obtain ⟨piv⟩ := six_pivots_of_restriction h.X h.p (h.selfDual 15).some
    (fun i _ => h.dominant i) gram (h.nonunit_indicator hm)
  exact rankFifteen_excluded_of_pivots piv.p piv.R piv.S piv.T piv.dualT piv.rr piv.rs
    piv.rt piv.ss piv.st piv.tt piv.support piv.ind card

end HeckeCenter
end CatLib.MoritaClassification
