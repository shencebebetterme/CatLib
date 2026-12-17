/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:50:26 +08:00
-/
module

public import Mathlib.Algebra.Group.Irreducible.Indecomposable
public import CatLib.LieTheory.RootSystem.Chambers
public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear

/-! # Weyl chambers form a single orbit -/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory
open RootPairing Set
variable {ι M N : Type*} [Fintype ι] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem]

omit [FiniteDimensional ℝ M] in
/-- The permutation on the finite set of roots determines a Weyl group element. -/
theorem finite_weylGroup : Finite P.weylGroup := by
  apply Finite.of_injective P.weylGroupToPerm
  intro g h he
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := P))
  intro i
  change g • P.root i = h • P.root i
  rw [P.weylGroup_apply_root, P.weylGroup_apply_root, he]

omit [Fintype ι] [FiniteDimensional ℝ M] [P.IsRootSystem] in
/-- Coroot hyperplane avoidance is invariant under the Weyl action. -/
theorem weylGroup_regular {s : M} (hs : ∀ i, P.coroot' i s ≠ 0) (w : P.weylGroup) :
    ∀ i, P.coroot' i (w • s) ≠ 0 := by
  intro i
  obtain ⟨j, rfl⟩ := w.val.indexEquiv.surjective i
  change P.coroot' _ (w.val.weightEquiv s) ≠ 0
  rw [w.val.coroot'_weightEquiv]
  exact hs j

omit [FiniteDimensional ℝ M] in
/-- Maximizing an invariant scalar product puts any point on the prescribed weak sides
of all root hyperplanes. This also applies to singular points on reflecting walls. -/
theorem exists_weylGroup_weak_sign (s t : M) :
    ∃ w : P.weylGroup, ∀ i, 0 ≤ P.coroot' i t * P.coroot' i (w • s) := by
  classical
  let := finite_weylGroup P
  let := Fintype.ofFinite P.weylGroup
  let B := P.posRootForm ℝ
  let score (w : P.weylGroup) := B.form (w • s) t
  obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  refine ⟨w, ?_⟩
  intro i
  have h := hw (weylGroup.ofIdx P i * w) (Finset.mem_univ _)
  change B.form ((weylGroup.ofIdx P i * w) • s) t ≤ B.form (w • s) t at h
  rw [mul_smul] at h
  change B.form (P.reflection i (w • s)) t ≤ _ at h
  rw [P.reflection_apply, LinearMap.map_sub₂, LinearMap.map_smul₂, smul_eq_mul] at h
  have scale : 2 * B.form t (P.root i) = P.coroot' i t * B.form (P.root i) (P.root i) := by
    rw [two_mul, ← eq_sub_iff_add_eq]
    nth_rw 1 [← B.isOrthogonal_reflection i]
    rw [P.reflection_apply, P.reflection_apply_self, LinearMap.map_sub₂,
      LinearMap.map_smul₂, smul_eq_mul, map_neg, map_neg, mul_neg, neg_sub_neg]
  have pos : 0 < B.form (P.root i) (P.root i) := by
    obtain ⟨a, ha, he⟩ := B.exists_pos_eq i
    simpa using he ▸ ha
  have hinner : 0 ≤ P.coroot' i (w • s) * B.form t (P.root i) := by
    rw [show B.form t (P.root i) = B.form (P.root i) t from B.symm.eq _ _]
    linarith
  by_contra! neg
  have bad := mul_neg_of_neg_of_pos neg pos
  nlinarith [congrArg (fun a => P.coroot' i (w • s) * a) scale]

/-- A Weyl group element sends a regular source point into any target chamber. -/
theorem exists_weylGroup_mem_chamber {s t : M} (hs : ∀ i, P.coroot' i s ≠ 0)
    (ht : ∀ i, P.coroot' i t ≠ 0) : ∃ w : P.weylGroup, w • s ∈ weylChamberAt P t := by
  obtain ⟨w, nonneg⟩ := exists_weylGroup_weak_sign P s t
  refine ⟨w, ?_⟩
  rw [weylChamberAt_eq_signRegion P ht]
  intro i
  exact lt_of_le_of_ne (nonneg i) (mul_ne_zero (ht i) (weylGroup_regular P hs w i)).symm

omit [Fintype ι] [P.IsRootSystem] in
/-- Transport of regular points transports their entire connected chambers. -/
theorem weylGroup_chamber_image {s : M} (hs : ∀ i, P.coroot' i s ≠ 0) (w : P.weylGroup) :
    (fun x : M => w • x) '' weylChamberAt P s = weylChamberAt P (w • s) := by
  rw [weylChamberAt_eq_signRegion P hs, weylChamberAt_eq_signRegion P (weylGroup_regular P hs w)]
  ext y
  obtain ⟨x, rfl⟩ : ∃ x : M, w • x = y := ⟨w⁻¹ • y, smul_inv_smul w y⟩
  constructor
  · rintro ⟨v, hv, he⟩ i
    replace he : v = x := (MulAction.injective w) he
    subst v
    obtain ⟨j, rfl⟩ := w.val.indexEquiv.surjective i
    change 0 < P.coroot' _ (w.val.weightEquiv s) * P.coroot' _ (w.val.weightEquiv x)
    simpa only [w.val.coroot'_weightEquiv] using hv j
  · intro h
    refine ⟨x, fun i => ?_, rfl⟩
    have h' := h (w.val.indexEquiv i)
    change 0 < P.coroot' _ (w.val.weightEquiv s) * P.coroot' _ (w.val.weightEquiv x) at h'
    simpa only [w.val.coroot'_weightEquiv] using h'

/-- For any two chambers, a Weyl group element carries the first onto the second. -/
theorem weylGroup_transitive_chambers {s t : M} (hs : ∀ i, P.coroot' i s ≠ 0)
    (ht : ∀ i, P.coroot' i t ≠ 0) :
    ∃ w : P.weylGroup, (fun x : M => w • x) '' weylChamberAt P s = weylChamberAt P t := by
  obtain ⟨w, hw⟩ := exists_weylGroup_mem_chamber P hs ht
  exact ⟨w, (weylGroup_chamber_image P hs w).trans (connectedComponentIn_eq hw).symm⟩

/-- Simple reflections of a fixed root basis generate enough transformations
to take any given regular chamber to any other (Kirillov 7.31). -/
theorem simpleReflections_transitive_chambers [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    {s t : M} (hs : ∀ i, P.coroot' i s ≠ 0) (ht : ∀ i, P.coroot' i t ≠ 0) :
    ∃ w ∈ Subgroup.closure (Equiv.reflection P '' (b.support : Set ι)),
      (fun x : M => w • x) '' weylChamberAt P s = weylChamberAt P t := by
  obtain ⟨w, hw⟩ := weylGroup_transitive_chambers P hs ht
  exact ⟨w.val, (closure_simpleReflections_eq_weylGroup P b).symm ▸ w.property, hw⟩

/-- A single element of the Weyl group takes the indecomposable positive roots
of the first polarization to those of the second (Kirillov 7.29). -/
theorem weylGroup_transitive_simpleSystems {s t : M} (hs : ∀ i, P.coroot' i s ≠ 0)
    (ht : ∀ i, P.coroot' i t ≠ 0) :
    ∃ w : P.weylGroup, ∀ i,
      IsAddIndecomposable P.root {j | 0 < P.coroot' j s} i ↔
      IsAddIndecomposable P.root {j | 0 < P.coroot' j t} (w.val.indexEquiv i) := by
  obtain ⟨w, hw⟩ := exists_weylGroup_mem_chamber P hs ht
  rw [weylChamberAt_eq_signRegion P ht] at hw
  have pos (i : ι) : 0 < P.coroot' i s ↔ 0 < P.coroot' (w.val.indexEquiv i) t := by
    have h := hw (w.val.indexEquiv i)
    change 0 < _ * P.coroot' _ (w.val.weightEquiv s) at h
    rw [w.val.coroot'_weightEquiv] at h
    rcases mul_pos_iff.mp h with h | h <;> grind
  have roots (i j k : ι) :
      P.root (w.val.indexEquiv i) = P.root (w.val.indexEquiv j) + P.root (w.val.indexEquiv k) ↔
      P.root i = P.root j + P.root k := by
    rw [RootPairing.Equiv.root_indexEquiv_eq_smul, RootPairing.Equiv.root_indexEquiv_eq_smul,
      RootPairing.Equiv.root_indexEquiv_eq_smul, ← smul_add]
    exact (MulAction.injective w.val).eq_iff
  refine ⟨w, fun i => ?_⟩
  constructor
  · rintro ⟨hi, hind⟩
    refine ⟨(pos i).mp hi, fun j hj k hk hsum => ?_⟩
    obtain ⟨a, rfl⟩ := w.val.indexEquiv.surjective j
    obtain ⟨b, rfl⟩ := w.val.indexEquiv.surjective k
    rcases hind a ((pos a).mpr hj) b ((pos b).mpr hk) ((roots i a b).mp hsum) with h | h
    · exact False.elim ((P.ne_zero a) h)
    · exact False.elim ((P.ne_zero b) h)
  · rintro ⟨hi, hind⟩
    refine ⟨(pos i).mpr hi, fun j hj k hk hsum => ?_⟩
    rcases hind _ ((pos j).mp hj) _ ((pos k).mp hk) ((roots i j k).mpr hsum) with h | h
    · exact False.elim ((P.ne_zero _) h)
    · exact False.elim ((P.ne_zero _) h)

end CatLib.LieTheory
