/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1166.
-/
module

public import CatLib.Topology.Homotopy.SphereCollapse
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Extending maps from the boundary of a compact convex body -/

open Metric Set unitInterval Topology

universe u

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- A null-homotopic map of the unit sphere of a finite-dimensional normed space extends to the
closed unit ball: the ball is the cone on the sphere. -/
theorem exists_extend_closedBall_of_nullhomotopic {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] {f : C(sphere (0 : V) 1, X)}
    (hf : f.Nullhomotopic) :
    ∃ g : C(closedBall (0 : V) 1, X),
      ∀ x : sphere (0 : V) 1, g ⟨x.1, sphere_subset_closedBall x.2⟩ = f x := by
  obtain ⟨y₀, ⟨H⟩⟩ := hf
  let q : C(I × sphere (0 : V) 1, closedBall (0 : V) 1) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : V), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere p.2, mul_one,
        Real.norm_of_nonneg (one_sub_nonneg p.1)]
      exact sub_le_self 1 (nonneg p.1)⟩, by fun_prop⟩
  obtain ⟨s₀⟩ : Nonempty (sphere (0 : V) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hsurj : Function.Surjective q := by
    rintro ⟨x, hx⟩
    rw [mem_closedBall_zero_iff] at hx
    by_cases h0 : x = 0
    · exact ⟨(1, s₀), Subtype.ext (by simp [q, h0])⟩
    · refine ⟨(⟨1 - ‖x‖, by linarith [norm_nonneg x], by linarith [norm_nonneg x]⟩,
        ⟨‖x‖⁻¹ • x, ?_⟩), Subtype.ext ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · simp [q, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hq : IsQuotientMap q := by
    have : CompactSpace (sphere (0 : V) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    exact q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  have hF : Function.FactorsThrough H.toContinuousMap q := fun a b hab => by
    have h := congrArg Subtype.val hab
    simp only [q, ContinuousMap.coe_mk] at h
    have ht : a.1 = b.1 := by
      have hn := congrArg norm h
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere a.2, norm_eq_of_mem_sphere b.2, mul_one,
        mul_one, Real.norm_of_nonneg (one_sub_nonneg a.1),
        Real.norm_of_nonneg (one_sub_nonneg b.1)] at hn
      exact Subtype.ext (by linarith)
    change H (a.1, a.2) = H (b.1, b.2)
    by_cases h1 : b.1 = 1
    · rw [ht, h1, H.apply_one, H.apply_one]
      rfl
    · rw [ht] at h ⊢
      rw [Subtype.ext (smul_right_injective V
        (sub_ne_zero.2 fun h' : (1 : ℝ) = b.1 => h1 (Subtype.ext h'.symm)) h)]
  refine ⟨hq.lift H.toContinuousMap hF, fun x => ?_⟩
  have e : (⟨x.1, sphere_subset_closedBall x.2⟩ : closedBall (0 : V) 1) = q (0, x) :=
    Subtype.ext (by simp [q])
  rw [e]
  exact (DFunLike.congr_fun (hq.lift_comp H.toContinuousMap hF) (0, x)).trans (H.apply_zero x)

/-- In a space with trivial `k`-th homotopy groups, `k ≥ 1`, every map of the `k`-sphere is
null-homotopic. -/
theorem nullhomotopic_of_subsingleton_homotopyGroup {k : ℕ} (hk : 0 < k)
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x))
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)) : g.Nullhomotopic :=
  by_contra fun hg =>
    EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic hk g hg (hπ _)

/-- **Extension to a convex body.** In a space with trivial `k`-th homotopy groups, `k ≥ 1`, a
map defined on the frontier of a compact convex set with interior points in a real vector space
of dimension `k + 1`, or on a space homeomorphic to it, extends to the whole. -/
theorem exists_extend_of_convex_body {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k) (hE : Module.finrank ℝ E = k + 1)
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x)) {K : Set E} (hc : Convex ℝ K)
    (hcpt : IsCompact K) (hne : (interior K).Nonempty) {Y : Type*} [TopologicalSpace Y]
    (e : Y ≃ₜ K) (B : Set Y) (hB : ∀ y, y ∈ B ↔ (e y : E) ∈ frontier K) (f : C(B, X)) :
    ∃ g : C(Y, X), ∀ y : B, g y = f y := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  have hfr : frontier (L.toHomeomorph '' K) = L.toHomeomorph '' frontier K :=
    (L.toHomeomorph.image_frontier K).symm
  have hc' : Convex ℝ (L '' K) :=
    hc.linear_image (L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
  have hne' : (interior (L '' K)).Nonempty := by
    have := L.toHomeomorph.image_interior K
    exact (hne.image L).mono this.subset
  have hcpt' : IsCompact (L '' K) := hcpt.image L.continuous
  obtain ⟨h, -, hcl, hfro⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc' hne' hcpt'.isBounded
  rw [hcpt'.isClosed.closure_eq] at hcl
  let T : E ≃ₜ EuclideanSpace ℝ (Fin (k + 1)) := L.toHomeomorph.trans h
  have hTK : T '' K = closedBall 0 1 := by
    rw [← hcl, ← Set.image_comp]
    rfl
  have hTF : T '' frontier K = sphere 0 1 := by
    rw [← hfro]
    refine Eq.trans ?_ (congrArg (h '' ·) hfr.symm)
    rw [← Set.image_comp]
    rfl
  let d : Y ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    e.trans ((T.image K).trans (Homeomorph.setCongr hTK))
  have hd : ∀ y, (d y : EuclideanSpace ℝ (Fin (k + 1))) = T (e y) := fun _ => rfl
  have hdB : ∀ y, y ∈ B ↔ (d y : EuclideanSpace ℝ (Fin (k + 1))) ∈ sphere 0 1 := fun y => by
    rw [hB, hd, ← hTF, T.injective.mem_set_image]
  let i : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, B) :=
    ⟨fun x => ⟨d.symm ⟨x.1, sphere_subset_closedBall x.2⟩, (hdB _).2 (by simp)⟩, by fun_prop⟩
  obtain ⟨g, hg⟩ := exists_extend_closedBall_of_nullhomotopic
    (nullhomotopic_of_subsingleton_homotopyGroup hk hπ (f.comp i))
  refine ⟨g.comp d, fun y => ?_⟩
  rw [comp_apply]
  refine (hg ⟨_, (hdB _).1 y.2⟩).trans ?_
  simp [i]

end ContinuousMap
