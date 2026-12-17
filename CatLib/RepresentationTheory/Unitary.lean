/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.RepresentationTheory.Semisimple

@[expose] public section

namespace CatLib.RepresentationTheory

open scoped InnerProductSpace

/-- If the complex inner product on `V` is preserved by the action `ρ`,
the orthogonal complement of each subrepresentation `W` is a subrepresentation. -/
noncomputable def orthogonalSubrepresentation {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V)
    (hρ : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w) (W : Subrepresentation ρ) :
    Subrepresentation ρ where
  toSubmodule := W.toSubmoduleᗮ
  apply_mem_toSubmodule g v hv := by
    intro w hw
    have hInv : ρ g (ρ g⁻¹ w) = w := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    calc
      inner ℂ w (ρ g v) = inner ℂ (ρ g (ρ g⁻¹ w)) (ρ g v) := by rw [hInv]
      _ = inner ℂ (ρ g⁻¹ w) v := hρ g _ _
      _ = 0 := hv _ (W.apply_mem_toSubmodule g⁻¹ hw)

/-- A finite-dimensional complex representation `ρ` preserving the given inner
product is completely reducible: every stable subspace has its stable orthogonal
complement. -/
theorem unitaryRepresentation_semisimple {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hρ : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w) :
    ρ.IsSemisimpleRepresentation := by
  constructor
  intro W
  refine ⟨orthogonalSubrepresentation ρ hρ W, ?_⟩
  constructor
  · apply disjoint_iff.mpr
    exact Subrepresentation.toSubmodule_injective W.toSubmodule.isCompl_orthogonal.inf_eq_bot
  · apply codisjoint_iff.mpr
    exact Subrepresentation.toSubmodule_injective W.toSubmodule.isCompl_orthogonal.sup_eq_top

/-- For a representation `ρ` of a finite group, summing all translates of
the positive Hermitian form `B` gives another positive Hermitian form. The
identity term alone ensures definiteness. -/
@[instance_reducible] noncomputable def sumTranslatedInner {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (B : InnerProductSpace.Core ℂ V) :
    InnerProductSpace.Core ℂ V where
  inner v w := ∑ g : G, B.inner (ρ g v) (ρ g w)
  conj_inner_symm v w := by simp only [map_sum, B.conj_inner_symm]
  re_inner_nonneg v := by
    rw [map_sum]
    exact Finset.sum_nonneg fun g _ => B.re_inner_nonneg (ρ g v)
  add_left x y z := by simp only [map_add, B.add_left, Finset.sum_add_distrib]
  smul_left x y r := by simp only [map_smul, B.smul_left, Finset.mul_sum]
  definite v hv := by
    have hsum : (∑ g : G, (B.inner (ρ g v) (ρ g v)).re) = 0 := by
      simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re hv
    have hterms := (Fintype.sum_eq_zero_iff_of_nonneg
      (fun g : G => B.re_inner_nonneg (ρ g v))).mp hsum
    have hterm := congrFun hterms (1 : G)
    apply B.definite
    exact Complex.ext (by simpa using hterm)
      (Complex.conj_eq_iff_im.mp (B.conj_inner_symm v v))

/-- Right translation permutes the summands of `sumTranslatedInner ρ B`,
so acting on both arguments by any `h` preserves the new product. -/
theorem sumTranslatedInner_invariant {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (B : InnerProductSpace.Core ℂ V)
    (h : G) (v w : V) :
    (sumTranslatedInner ρ B).inner (ρ h v) (ρ h w) = (sumTranslatedInner ρ B).inner v w := by
  change (∑ g : G, B.inner (ρ g (ρ h v)) (ρ g (ρ h w))) = _
  simp only [← Module.End.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g => B.inner (ρ g v) (ρ g w))

/-- A real-valued unit character of a compact group has `|χ g| = 1`.
Translation of a point where the absolute value attains its maximum gives the upper bound.
Applying that bound to `g⁻¹` gives equality (Kirillov, Lemma 4.35). -/
theorem abs_character_eq_one_of_compact {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (χ : G →* ℝˣ) (hc : Continuous (fun x ↦ (χ x : ℝ))) (g : G) :
    |(χ g : ℝ)| = 1 := by
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.abs.continuousOn
  have hle (x : G) : |(χ x : ℝ)| ≤ 1 := by
    have h := ha (Set.mem_univ (x * a))
    change |(χ (x * a) : ℝ)| ≤ |(χ a : ℝ)| at h
    rw [map_mul, Units.val_mul, abs_mul] at h
    exact (mul_le_mul_iff_of_pos_right (abs_pos.mpr (χ a).ne_zero)).mp (by simpa using h)
  apply le_antisymm (hle g)
  have h := hle g⁻¹
  simpa [map_inv, abs_inv, inv_le_one₀ (abs_pos.mpr (χ g).ne_zero)] using h

end CatLib.RepresentationTheory
