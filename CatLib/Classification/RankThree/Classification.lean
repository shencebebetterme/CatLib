/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionRing.RankThree.Casimir
public import CatLib.Classification.RankThree.Cubic.CubicClassification
public import CatLib.Classification.RankThree.Quadratic.QuadraticSpherical
public import CatLib.FusionCategory.PointedCriterion
public import CatLib.FusionCategory.Pointed.Spherical
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.Classification.RankThree.NearGroup.NearGroupSpherical
public import CatLib.Classification.RankThree.SphericalCover.SignedFieldBasis
public import CatLib.Classification.RankThree.SphericalCover.SignedFieldTrace
public import CatLib.Classification.RankThree.SphericalCover.SignedConjugates
public import CatLib.Models.RankThree.Tables
public import CatLib.Classification.RankThree.Moments.Moments
public import CatLib.Classification.RankThree.Moments.CenterIndicatorBound
public import CatLib.Classification.RankThree.Moments.SphericalMoments
public import CatLib.Classification.RankThree.SphericalCover.SignedCover
public import CatLib.Classification.RankThree.Cubic.CyclotomicCodegrees
public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.FusionRing.RankThree.NormalForms
public import CatLib.FusionRing.RankThree.Character
public import CatLib.FusionRing.RankThree.SmallDimension

/-! # Exhaustion of the complex rank-three fusion rules -/

@[expose] public section
open CatLib.FusionCenter

namespace CatLib.RankThree

/-- Extract a self-dual parameter record, or identify the pointed table, from
the coefficient identities for any table of rank three labeled with unit zero. -/
theorem table_normal_form {t : FusionTable 3} {d : Fin 3 → Fin 3} (h : t.Laws 0 d) :
    t = pointedTable ∨ ∃ p : Parameters, t = selfDualTable p.k p.l p.m p.n := by
  have hinv : Function.Involutive d := h.2.2.1
  have hd₀ : d 0 = 0 := by
    by_contra he
    have hh := h.2.2.2.1 0 0
    simp [he, h.1] at hh
  have hne (i : Fin 3) (hi : i ≠ 0) : d i ≠ 0 := by
    intro hi'
    exact hi (hinv.injective (hi'.trans hd₀.symm))
  have h1 := hne 1 (by decide)
  have h2 := hne 2 (by decide)
  by_cases hx : d 1 = 1
  · have hyn : d 2 ≠ 1 := by
      intro e
      exact (by decide : (2 : Fin 3) ≠ 1) (hinv.injective (e.trans hx.symm))
    have he : d = id := by
      funext i
      fin_cases i
      · exact hd₀
      · exact hx
      · change d 2 = 2
        omega
    subst d
    have ht := self_dual_normal_form h
    have hlaws := h
    rw [ht] at hlaws
    exact Or.inr ⟨⟨_, _, _, _, (selfDualTable_laws ..).mp hlaws⟩, ht⟩
  · have h₁ : d 1 = 2 := by omega
    have h₂ : d 2 = 1 := by simpa only [h₁] using hinv 1
    exact Or.inl (non_self_dual_normal_form h h₁ h₂)

theorem Parameters.swap_b (p : Parameters) : p.swap.b = p.b := by
  simp only [Parameters.swap, Parameters.b]
  ring

theorem Parameters.swap_c (p : Parameters) : p.swap.c = p.c := by
  have h : (p.k : ℤ)^2 + (p.l : ℤ)^2 = (p.k : ℤ)*p.n + (p.l : ℤ)*p.m + 1 := by
    exact_mod_cast p.assoc
  have e : 2*((p.l : ℤ)^2 - (p.k : ℤ)*p.n)-1 = -(2*((p.k : ℤ)^2-(p.l : ℤ)*p.m)-1) := by
    linarith
  unfold Parameters.c
  rw [p.swap_b]
  simp only [Parameters.swap, e]
  ring

/-- The ring conclusion of Proposition 4.3. A cubic table satisfying the Section 4
bound has the even SU(2)₅ parameters, up to exchanging its two simples. -/
theorem Parameters.cubic_classification (p : Parameters) (hirr : p.IsCubic)
    (hbound : 2*p.c ≤ 7*p.b) : p.k = 1 ∧ p.l = 1 ∧ p.m+p.n = 1 := by
  have hl : p.l ≠ 0 := fun e => p.not_cubic_of_zero_l e hirr
  have hk : p.k ≠ 0 := by
    intro e
    have hswap : p.swap.IsCubic := by
      simpa only [Parameters.IsCubic, Parameters.codegreePolynomial, Parameters.swap_b,
        Parameters.swap_c] using hirr
    exact p.swap.not_cubic_of_zero_l e hswap
  exact p.cubic_parameters (by omega) (by omega) hbound

private theorem swapped (k l m n : ℕ) :
    (selfDualTable k l m n).Isomorphic (selfDualTable l k n m) := by
  refine ⟨Equiv.swap 1 2, ?_⟩
  intro i j o
  fin_cases i <;> fin_cases j <;> fin_cases o <;> simp [Equiv.swap_apply_def, selfDualTable]

private theorem near_row (m : ℕ) (hm : m ≤ 2) : ∃ a, selfDualTable 1 0 m 0 = table a := by
  interval_cases m
  · exact ⟨.ising, rfl⟩
  · exact ⟨.repS3, rfl⟩
  · exact ⟨.evenE6, rfl⟩

/-- The four possible self-dual tables follow from the two-moment estimate
and the positive character of the table. Includes both choices of labels. -/
theorem self_dual_classification (p : Parameters) (d : Fin 3 → ℝ)
    (hd : (selfDualTable p.k p.l p.m p.n).DimensionCharacter d)
    (hm : p.TwoMomentBound (d 1) (d 2)) :
    ∃ a, (selfDualTable p.k p.l p.m p.n).Isomorphic (table a) := by
  have hu := hd.map_mul 0 0
  simp [selfDualTable, Fin.sum_univ_three] at hu
  have h0 : d 0 = 1 := by
    exact (mul_eq_left₀ (hd.positive 0).ne').mp hu
  have hx := hd.map_mul 1 1
  have hy := hd.map_mul 2 2
  have hxy := hd.map_mul 1 2
  simp [selfDualTable, Fin.sum_univ_three, h0] at hx hy hxy
  have heq {s t : FusionTable 3} (e : s = t) : s.Isomorphic t :=
    ⟨Equiv.refl _, fun _ _ _ => congrFun (congrFun (congrFun e _) _) _⟩
  by_cases hl : p.l = 0
  · obtain ⟨hk, hn⟩ := p.near_group hl
    have h2 : d 2 = 1 := by
      simp [hl, hk] at hxy
      rcases mul_eq_zero.mp (show d 1 * (d 2-1) = 0 by linarith) with e | e
      · exact False.elim ((hd.positive 1).ne' e)
      · linarith
    have hxx : (d 1)^2 = 2+p.m*d 1 := by
      simp [hk, h2] at hx
      linarith only [hx]
    have hm' := p.near_group_multiplicity hl (hd.positive 1) hxx (by simpa [h2] using hm)
    obtain ⟨a, ha⟩ := near_row p.m hm'
    exact ⟨a, heq (by simpa [hk, hl, hn] using ha)⟩
  by_cases hk : p.k = 0
  · have hsl : p.swap.l = 0 := hk
    obtain ⟨hk', hn'⟩ := p.swap.near_group hsl
    change p.l = 1 at hk'
    change p.m = 0 at hn'
    have h1 : d 1 = 1 := by
      simp [hk, hk'] at hxy
      rcases mul_eq_zero.mp (show d 2 * (d 1-1) = 0 by linarith) with e | e
      · exact False.elim ((hd.positive 2).ne' e)
      · linarith
    have hyy : (d 2)^2 = 2+p.swap.m*d 2 := by
      change (d 2)^2 = 2 + p.n*d 2
      simp [hk', h1] at hy
      linarith only [hy]
    have hm' : p.swap.TwoMomentBound (d 2) 1 := by
      simpa [Parameters.TwoMomentBound, Parameters.swap_b, Parameters.swap_c,
        h1, add_comm, add_left_comm, add_assoc] using hm
    obtain ⟨a, ha⟩ := near_row p.n (p.swap.near_group_multiplicity hsl (hd.positive 2) hyy hm')
    refine ⟨a, ?_⟩
    rw [← ha, hk, hk', hn']
    exact swapped ..
  obtain ⟨K, L, mn⟩ := p.positive_parameters (hd.positive _) (hd.positive _) (by omega)
    (by omega) hm hxy
  refine ⟨.evenSU2Five, ?_⟩
  rcases (show p.m = 0 ∨ p.m = 1 by omega) with M | M
  · rw [K, L, M, show p.n = 1 by omega]
    exact swapped ..
  · apply heq
    rw [K, L, M, show p.n = 0 by omega]
    rfl

/-- A based rank-three table belongs to one of the five families when its positive
character satisfies the two-moment bound in every self-dual presentation. -/
theorem classification_of_two_moments {t : FusionTable 3} {dual : Fin 3 → Fin 3}
    (h : t.Laws 0 dual)
    (hm : ∀ p : Parameters, t = selfDualTable p.k p.l p.m p.n →
      p.TwoMomentBound (p.dimension 1) (p.dimension 2)) :
    ∃ a, t.Isomorphic (table a) := by
  rcases table_normal_form h with rfl | ⟨p, ht⟩
  · exact ⟨.pointed, Equiv.refl _, fun _ _ _ => rfl⟩
  · have hmoment := hm p ht
    rw [ht]
    exact self_dual_classification p p.dimension p.dimension_character hmoment

/-- Rational global Frobenius–Perron dimension singles out the pointed, Ising
and S₃ tables. This applies to every based table satisfying the fusion laws. -/
theorem rational_globalFPDim_iff {t : FusionTable 3} {d : Fin 3 → Fin 3} (h : t.Laws 0 d) :
    (∃ q : ℚ, t.globalFPDim = q) ↔
      t.Isomorphic (table .pointed) ∨ t.Isomorphic (table .ising) ∨ t.Isomorphic (table .repS3) := by
  have refl (s : FusionTable 3) : s.Isomorphic s := ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  constructor
  · rintro ⟨q, hq⟩
    rcases table_normal_form h with rfl | ⟨p,rfl⟩
    · exact Or.inl (refl _)
    · right
      rcases p.coefficients_of_rational_globalFPDim q hq with ⟨hk,hl,hn,hm⟩ | ⟨hl,hk,hm,hn⟩
      · rw [hk,hl,hn]
        rcases (show p.m = 0 ∨ p.m = 1 by omega) with e | e <;> rw [e]
        · exact Or.inl (refl _)
        · exact Or.inr (refl _)
      · rw [hk,hl,hm]
        rcases (show p.n = 0 ∨ p.n = 1 by omega) with e | e <;> rw [e]
        · exact Or.inl (swapped ..)
        · exact Or.inr (swapped ..)
  · rintro (hp | hi | hs)
    · exact ⟨3, hp.globalFPDim_eq.trans (by simpa [table] using pointed_globalFPDim)⟩
    · exact ⟨4, hi.globalFPDim_eq.trans (by simpa [table] using ising_globalFPDim)⟩
    · exact ⟨6, hs.globalFPDim_eq.trans (by simpa [table] using repS3_globalFPDim)⟩
/-- Every based fusion table below the dimension of the multiplicity-three
near-group ring is one of the five published tables. -/
theorem classification_below_cutoff {t : FusionTable 3} {d : Fin 3 → Fin 3}
    (h : t.Laws 0 d) (hD : t.globalFPDim < dimensionCutoff) :
    ∃ a, t.Isomorphic (table a) := by
  have refl (s : FusionTable 3) : s.Isomorphic s := ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  rcases table_normal_form h with rfl | ⟨p,rfl⟩
  · exact ⟨.pointed,refl _⟩
  · rcases p.coefficients_below_cutoff hD with ⟨hk,hl,hn,hm⟩ | ⟨hl,hk,hm,hn⟩ | ⟨hk,hl,hs⟩
    · obtain ⟨a,ha⟩ := near_row p.m hm
      exact ⟨a, by rw [hk,hl,hn,ha]; exact refl _⟩
    · obtain ⟨a,ha⟩ := near_row p.n hn
      exact ⟨a, by rw [hk,hl,hm,← ha]; exact swapped ..⟩
    · refine ⟨.evenSU2Five,?_⟩
      rw [hk,hl]
      rcases (show p.m = 0 ∨ p.m = 1 by omega) with e | e
      · rw [e,show p.n = 1 by omega]
        exact swapped ..
      · rw [e,show p.n = 0 by omega]
        exact refl _

/-- The five source rows have distinct global FP dimensions. -/
theorem globalFPDim_injective : Function.Injective (fun a => (table a).globalFPDim) := by
  intro a b h
  have he := evenE6_globalFPDim_bounds
  have hs := evenSU2Five_globalFPDim_bounds
  cases a <;> cases b <;> first | rfl | (
    simp only [table,pointed_globalFPDim,ising_globalFPDim,repS3_globalFPDim] at h
    linarith only [h,he.1,he.2,hs.1,hs.2])

/-- The dimension interval selects precisely the five based rings and the
global dimension identifies the row uniquely within that interval. -/
theorem below_cutoff_iff {t : FusionTable 3} {d : Fin 3 → Fin 3} (h : t.Laws 0 d) :
    t.globalFPDim < dimensionCutoff ↔ ∃! a, t.Isomorphic (table a) := by
  constructor
  · intro hD
    obtain ⟨a,ha⟩ := classification_below_cutoff h hD
    exact ⟨a,ha,fun b hb => globalFPDim_injective (hb.globalFPDim_eq.symm.trans ha.globalFPDim_eq)⟩
  · rintro ⟨a,ha,_⟩
    rw [ha.globalFPDim_eq]
    have he := evenE6_globalFPDim_bounds.2
    have hs := evenSU2Five_globalFPDim_bounds.2
    cases a <;> simp only [table,pointed_globalFPDim,ising_globalFPDim,repS3_globalFPDim] <;>
      linarith only [fourteen_lt_dimensionCutoff, he, hs]

/-- The sharp dimension bound fails at equality for based rings. -/
theorem first_omitted_based_ring :
    (selfDualTable 1 0 3 0).Laws 0 id ∧
    (selfDualTable 1 0 3 0).globalFPDim = dimensionCutoff ∧
    ∀ a, ¬ (selfDualTable 1 0 3 0).Isomorphic (table a) := by
  refine ⟨by decide, near_group_three_globalFPDim, ?_⟩
  intro a ⟨e,he⟩
  have hb : ∀ a i j k, table a i j k ≤ 2 := by decide
  have h3 := (he 1 1 1).symm.trans (show selfDualTable 1 0 3 0 1 1 1 = 3 from rfl)
  have := hb a (e 1) (e 1) (e 1)
  omega

section Categories

open CategoryTheory CatLib

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (e : Fin 3 ≃ SimpleClass C) (he : e 0 = fusionUnitClass ℂ)

include he in
/-- Unconditional ring-theoretic dichotomy for the Grothendieck table of any
rank-three complex fusion category with its unit labeled zero. -/
theorem category_normal_form :
    categoryTable ℂ e = pointedTable ∨ ∃ p : Parameters,
      categoryTable ℂ e = selfDualTable p.k p.l p.m p.n := by
  apply table_normal_form
  simpa only [← he, Equiv.symm_apply_apply] using categoryTable_laws ℂ e

include he in
/-- Conditional version of the ring-exhaustion assertion of Theorem 1.1 for
the actual Grothendieck table. The remaining input is Proposition 5.1's
moment bound for the positive character. -/
theorem category_classification_of_two_moments
    (hm : ∀ p : Parameters, categoryTable ℂ e = selfDualTable p.k p.l p.m p.n →
      p.TwoMomentBound (p.dimension 1) (p.dimension 2)) :
    ∃ a, (categoryTable ℂ e).Isomorphic (table a) := by
  apply classification_of_two_moments (dual := fun i => e.symm (fusionDualClass ℂ (e i))) _ hm
  simpa only [← he, Equiv.symm_apply_apply] using categoryTable_laws ℂ e

include he in
/-- Classification of the based Grothendieck rings of weakly integral complex
fusion categories of rank three. The three global dimensions are 3, 4 and 6. -/
theorem weaklyIntegral_classification_iff :
    IsWeaklyIntegralFusion (C := C) ℂ ↔
      (categoryTable ℂ e).Isomorphic (table .pointed) ∨
      (categoryTable ℂ e).Isomorphic (table .ising) ∨
      (categoryTable ℂ e).Isomorphic (table .repS3) := by
  have laws : (categoryTable ℂ e).Laws 0 (fun i => e.symm (fusionDualClass ℂ (e i))) := by
    simpa only [← he, Equiv.symm_apply_apply] using categoryTable_laws ℂ e
  have hD := categoryTable_globalFPDim ℂ e
  constructor
  · rintro ⟨z,hz⟩
    exact (rational_globalFPDim_iff laws).mp ⟨z, by simpa using hD.trans hz⟩
  · rintro (hp | hi | hs)
    · exact ⟨3, hD.symm.trans (hp.globalFPDim_eq.trans (by simpa [table] using pointed_globalFPDim))⟩
    · exact ⟨4, hD.symm.trans (hi.globalFPDim_eq.trans (by simpa [table] using ising_globalFPDim))⟩
    · exact ⟨6, hD.symm.trans (hs.globalFPDim_eq.trans (by simpa [table] using repS3_globalFPDim))⟩

/-- For a rank-three fusion category, rational global Frobenius–Perron
dimension is equivalent to weak integrality. -/
theorem rational_globalFPDim_iff_weaklyIntegral (hr : Fintype.card (SimpleClass C) = 3) :
    (∃ q : ℚ, fusionGlobalFPDim (C := C) ℂ = q) ↔ IsWeaklyIntegralFusion (C := C) ℂ := by
  let l := (Fintype.equivFinOfCardEq hr).symm
  let f := (Equiv.swap 0 (l.symm (fusionUnitClass ℂ))).trans l
  have hf : f 0 = fusionUnitClass ℂ := by simp [f]
  have laws : (categoryTable ℂ f).Laws 0 (fun i => f.symm (fusionDualClass ℂ (f i))) := by
    simpa only [← hf, Equiv.symm_apply_apply] using categoryTable_laws ℂ f
  rw [← categoryTable_globalFPDim ℂ f, rational_globalFPDim_iff laws,
    weaklyIntegral_classification_iff f hf]
include he in
/-- Rank-three classification over the full range below the first excluded
based ring, without pivotal, braided or weak-integrality hypotheses. -/
theorem category_classification_below_cutoff
    (hD : fusionGlobalFPDim (C := C) ℂ < dimensionCutoff) :
    ∃ a, (categoryTable ℂ e).Isomorphic (table a) := by
  apply classification_below_cutoff (d := fun i => e.symm (fusionDualClass ℂ (e i)))
  · simpa only [← he, Equiv.symm_apply_apply] using categoryTable_laws ℂ e
  · simpa [categoryTable_globalFPDim] using hD

include he in
/-- Every pivotal rank-three complex fusion category has one of the five
listed Grothendieck rings. The existence of a pivot is the only additional
categorical hypothesis. -/
theorem classification_of_pivotal (p : PivotalStructure C) :
    ∃ a, (categoryTable ℂ e).Isomorphic (table a) := by
  have hr : Fintype.card (SimpleClass C) = 3 := by simpa using (Fintype.card_congr e).symm
  by_cases rat : ∃ q : ℚ, fusionGlobalFPDim (C := C) ℂ = q
  · have weak := (rational_globalFPDim_iff_weaklyIntegral hr).mp rat
    rcases (weaklyIntegral_classification_iff e he).mp weak with h | h | h
    · exact ⟨.pointed, h⟩
    · exact ⟨.ising, h⟩
    · exact ⟨.repS3, h⟩
  · apply category_classification_of_two_moments e he
    intro P ht
    have sd := selfDualSimples_of_table e he ht
    have hs : p.IsSpherical := fun X => FusionCenter.pivotalDimension_iso p (SelfDualSphericalization.objectSelfDual sd X).some
    obtain ⟨τ, hτ⟩ := conjugate_spherical_to_FP p hs P e he ht rat
    exact twoMomentBound_of_conjugate p hs P e he ht τ hτ

include he in
/-- Without a pivotality assumption, a rank-three near-group category over
the group of order two has multiplicity zero, one, or two. -/
theorem near_group_multiplicity_le_two {m : ℕ} (ht : categoryTable ℂ e = selfDualTable 1 0 m 0) :
    m ≤ 2 := by
  obtain ⟨p, _⟩ := near_group_spherical e he ht
  obtain ⟨a, g, hg⟩ := classification_of_pivotal e he p
  have hb : ∀ a i j k, table a i j k ≤ 2 := by decide
  have h := hg 1 1 1
  rw [ht] at h
  exact (show m = table a (g 1) (g 1) (g 1) from h) ▸ hb a (g 1) (g 1) (g 1)

include he in
/-- Every categorification of any of the five listed rings is spherical.
Together with pivotal exhaustion this characterizes exactly the remaining
existence question for an arbitrary rank-three category. -/
theorem spherical_iff_listed : AdmitsSphericalStructure C ↔
    ∃ a, (categoryTable ℂ e).Isomorphic (table a) := by
  constructor
  · rintro ⟨p, _⟩
    exact classification_of_pivotal e he p
  · rintro ⟨a, g, h⟩
    let f := g.symm.trans e
    have ht : categoryTable ℂ f = table a := by
      funext i j k
      simpa only [f, categoryTable, Equiv.trans_apply, Equiv.apply_symm_apply] using h (g.symm i) (g.symm j) (g.symm k)
    have hf : f 0 = fusionUnitClass ℂ := by
      have laws := categoryTable_laws ℂ f
      let u := f.symm (fusionUnitClass ℂ)
      have one : categoryTable ℂ f u 0 0 = 1 := by simpa using laws.1 0 0
      rw [ht, (table_laws a).2.1 u 0] at one
      split_ifs at one with eq
      · exact eq ▸ f.apply_symm_apply _
    cases a with
    | pointed =>
      have pointed := pointed_of_table_inverses f hf (fun i => -i)
        (fun i k => by rw [ht]; simp [table, pointedTable, eq_comm])
        (fun i k => by rw [ht]; simp [table, pointedTable, eq_comm])
      obtain ⟨p, hs, _⟩ := CatLib.pointed_spherical pointed
      exact ⟨p, hs⟩
    | ising | repS3 | evenE6 => exact near_group_spherical f hf ht
    | evenSU2Five => exact cubic_categorification_spherical f hf ht

include he in
/-- Every weakly integral complex rank-three category admits a spherical structure. -/
theorem weaklyIntegral_spherical (h : IsWeaklyIntegralFusion (C := C) ℂ) : AdmitsSphericalStructure C := by
  apply (spherical_iff_listed e he).mpr
  rcases (weaklyIntegral_classification_iff e he).mp h with hi | hi | hi
  · exact ⟨.pointed, hi⟩
  · exact ⟨.ising, hi⟩
  · exact ⟨.repS3, hi⟩

include he in
/-- Theorem 1.1, exhaustion. Every complex rank-three fusion category has one
of the five Grothendieck tables, up to relabeling its simple objects. -/
theorem category_classification : ∃ a, (categoryTable ℂ e).Isomorphic (table a) := by
  classical
  have refl (s : FusionTable 3) : s.Isomorphic s := ⟨Equiv.refl _, fun _ _ _ => rfl⟩
  have hr : Fintype.card (SimpleClass C) = 3 := by simpa using (Fintype.card_congr e).symm
  by_cases rat : ∃ q : ℚ, fusionGlobalFPDim (C := C) ℂ = q
  · exact (spherical_iff_listed e he).mp
      (weaklyIntegral_spherical e he ((rational_globalFPDim_iff_weaklyIntegral hr).mp rat))
  rcases category_normal_form e he with point | ⟨P, ht⟩
  · exact ⟨.pointed, point ▸ refl _⟩
  by_cases hl : P.l = 0
  · obtain ⟨hk,hn⟩ := P.near_group hl
    rw [hk,hl,hn] at ht
    exact (spherical_iff_listed e he).mp (near_group_spherical e he ht)
  by_cases hk : P.k = 0
  · obtain ⟨hl',hm⟩ := P.swap.near_group (show P.swap.l = 0 from hk)
    change P.l = 1 at hl'
    change P.m = 0 at hm
    rw [hk,hl',hm] at ht
    let g : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let f := g.trans e
    have hf : f 0 = fusionUnitClass ℂ := by simpa [f, g, Equiv.swap_apply_def] using he
    have ft : categoryTable ℂ f = selfDualTable 1 0 P.n 0 := by
      funext i j k
      change categoryTable ℂ e (g i) (g j) (g k) = _
      rw [ht]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [g, Equiv.swap_apply_def, selfDualTable]
    exact (spherical_iff_listed e he).mp (near_group_spherical f hf ft)
  by_cases cubic : P.IsCubic
  · obtain ⟨k,l,mn⟩ := cubic_category_parameters P cubic e he ht
    refine ⟨.evenSU2Five, ?_⟩
    rw [ht,k,l]
    rcases (show P.m = 0 ∨ P.m = 1 by omega) with m | m
    · rw [m, show P.n = 1 by omega]
      exact swapped ..
    · rw [m, show P.n = 0 by omega]
      exact refl _
  · apply (spherical_iff_listed e he).mp
    apply quadratic_mixed_spherical e he P cubic ht _ (by omega) (by omega)
    rintro ⟨q,hq⟩
    exact rat ⟨q, by exact_mod_cast hq.symm⟩

include he in
/-- The five based Grothendieck rings are pairwise distinct, so the row of
Table 1 belonging to a category is unique. -/
theorem category_classification_unique : ∃! a, (categoryTable ℂ e).Isomorphic (table a) := by
  obtain ⟨a, g, hg⟩ := category_classification e he
  refine ⟨a, ⟨g, hg⟩, ?_⟩
  rintro b ⟨f, hf⟩
  apply eq_of_isomorphic
  refine ⟨f.symm.trans g, fun i j k => ?_⟩
  simpa using (hf (f.symm i) (f.symm j) (f.symm k)).symm.trans (hg _ _ _)

/-- Theorem 1.1 in based-ring form. The universal Grothendieck ring of any
rank-three complex fusion category is isomorphic to a unique listed ring by
an isomorphism carrying the distinguished basis to the simple classes. -/
theorem grothendieck_ring_classification (hr : Fintype.card (SimpleClass C) = 3) :
    ∃! a, Nonempty (Categorification (table_laws a).basedRingData ℂ C) := by
  let l := (Fintype.equivFinOfCardEq hr).symm
  let f := (Equiv.swap 0 (l.symm (fusionUnitClass ℂ))).trans l
  have hf : f 0 = fusionUnitClass ℂ := by simp [f]
  have reverse {s t : FusionTable 3} (h : s.Isomorphic t) : t.Isomorphic s := by
    obtain ⟨g,hg⟩ := h
    exact ⟨g.symm, fun i j k => by simpa using (hg (g.symm i) (g.symm j) (g.symm k)).symm⟩
  obtain ⟨a,ha,unique⟩ := category_classification_unique f hf
  refine ⟨a, (categorification_iff_isomorphic ℂ f (table_laws a)).mpr (reverse ha), ?_⟩
  intro b hb
  exact unique b (reverse ((categorification_iff_isomorphic ℂ f (table_laws b)).mp hb))

/-- Theorem 4.4. Every rank-three complex fusion category admits a spherical
structure, with no choice of labeling in the statement. -/
theorem category_admits_spherical (hr : Fintype.card (SimpleClass C) = 3) :
    AdmitsSphericalStructure C := by
  let l := (Fintype.equivFinOfCardEq hr).symm
  let f := (Equiv.swap 0 (l.symm (fusionUnitClass ℂ))).trans l
  have hf : f 0 = fusionUnitClass ℂ := by simp [f]
  exact (spherical_iff_listed f hf).mpr (category_classification f hf)

open FusionCenter
attribute [local instance] centerRigid

/-- The sphericality theorem supplies a single pivot for which the squared-twist
identity holds simultaneously on every object of a rank-three category. Taking
the two nonunit simple representatives gives their two trace identities. -/
theorem rank_three_squared_twist (hr : Fintype.card (SimpleClass C) = 3) :
    ∃ (p : PivotalStructure C) (hs : p.IsSpherical), ∀ V : C,
      letI := fusionCategory_center ℂ C
      let r := FusionCenter.ribbonCenterOfSpherical ℂ p hs
      let Z := centralInductionObj ℂ V
      ribbonTrace ℂ r Z ((End.of (r.θ.hom.app Z) ^ 2).asHom) =
        (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) * secondIndicator p V := by
  obtain ⟨p,hs⟩ := category_admits_spherical hr
  exact ⟨p, hs, spherical_induction_secondIndicator_all p hs⟩

end Categories

end CatLib.RankThree
