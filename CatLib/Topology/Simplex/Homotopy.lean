/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Topology.Simplex.Cube
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-! # Extending homotopies over disks and prisms

The cubical retraction applies to any pair homeomorphic to a disk and its
boundary. Contractibility of the target then fills the boundary of a prism
and gives homotopies relative to a simplex boundary.
-/

noncomputable section

open Set Convexity
open scoped Convexity.StdSimplex
open scoped unitInterval Topology

variable {Y : Type*} [TopologicalSpace Y]

namespace Cube.Relative


/-- Transport the cubical homotopy extension property along a homeomorphism of
pairs. We use it both on a simplex and on the prism over it. -/
theorem exists_homotopy_extend {n : ℕ} {Z : Type*} [TopologicalSpace Z]
    (e : (I^(Fin n)) ≃ₜ Z) (B : Set Z) (hB : ∀ c, e c ∈ B ↔ c ∈ Cube.boundary (Fin n))
    (f : C(Z, Y)) (H : C(B × I, Y)) (h : ∀ x, H (x, 0) = f x.1) :
    ∃ G : C(Z × I, Y), (∀ x, G (x, 0) = f x) ∧ ∀ x t, G (x.1, t) = H (x, t) := by
  classical
  let K₁ : Set ↥(openBox n) := {z | z.1.2 = 0}
  let K₂ : Set ↥(openBox n) := {z | z.1.1 ∈ Cube.boundary (Fin n)}
  have hK₁ : IsClosed K₁ :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hK₂ : IsClosed K₂ :=
    (isClosed_boundary n).preimage (continuous_fst.comp continuous_subtype_val)
  let φ : ↥(openBox n) → Y := fun z =>
    if hz : z.1.1 ∈ Cube.boundary (Fin n) then
      H (⟨e z.1.1, (hB z.1.1).2 hz⟩, z.1.2)
    else f (e z.1.1)
  have hcover : K₁ ∪ K₂ = univ := eq_univ_of_forall fun z => z.2
  have hφ : Continuous φ := by
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK₁ hK₂
    · refine (f.continuous.comp (e.continuous.comp (continuous_fst.comp
        continuous_subtype_val))).continuousOn.congr fun z hz => ?_
      simp only [φ]
      split_ifs with hb
      · rw [show z.1.2 = 0 from hz]
        exact h _
      · rfl
    · rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (H.continuous.comp (Continuous.prodMk (Continuous.subtype_mk
        (e.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp
          continuous_subtype_val))) fun z : K₂ => (hB _).2 z.2)
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) fun z => ?_
      change _ = dite (z.1.1.1 ∈ Cube.boundary (Fin n)) _ _
      rw [dite_eq_left (show z.1.1.1 ∈ Cube.boundary (Fin n) from z.2)]
      rfl
  refine ⟨⟨fun z => φ ⟨boxProj n (e.symm z.1, z.2), boxProj_mem _⟩, hφ.comp
    (Continuous.subtype_mk ((boxProj n).continuous.comp (by fun_prop)) _)⟩, fun x => ?_,
    fun x t => ?_⟩
  · simp only [ContinuousMap.coe_mk, φ, boxProj_of_mem (Or.inl (rfl : ((e.symm x, (0 : I))).2 = 0))]
    split_ifs with hb
    · simp only [h, Homeomorph.apply_symm_apply]
    · rw [Homeomorph.apply_symm_apply]
  · have hb : e.symm x.1 ∈ Cube.boundary (Fin n) :=
      (hB _).1 (by
        rw [Homeomorph.apply_symm_apply]
        exact x.2)
    simp only [ContinuousMap.coe_mk, φ, boxProj_of_mem (Or.inr hb :
      (e.symm x.1, t) ∈ openBox n), dite_eq_left hb]
    exact congrArg (fun y => H (y, t)) (Subtype.ext (e.apply_symm_apply x.1))

/-- Maps on the boundary of a disk extend when the target contracts. -/
theorem extend_of_contractible [ContractibleSpace Y]
    {n : ℕ} {Z : Type*} [TopologicalSpace Z] (e : (I^(Fin n)) ≃ₜ Z)
    (B : Set Z) (hB : ∀ c, e c ∈ B ↔ c ∈ Cube.boundary (Fin n)) (f : C(B, Y)) :
    ∃ g : C(Z, Y), ∀ x : B, g x = f x := by
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic Y
  let h : C(B × I, Y) := ⟨fun p => H.symm (p.2, f p.1),
    H.symm.continuous.comp (continuous_snd.prodMk (f.continuous.comp continuous_fst))⟩
  obtain ⟨G, _, eG⟩ := exists_homotopy_extend e B hB (ContinuousMap.const Z y) h
    (fun x => H.symm.apply_zero _)
  exact ⟨⟨fun z => G (z, 1), by fun_prop⟩, fun x =>
    (eG x 1).trans (H.symm.apply_one _)⟩

/-- Regard the first coordinate as time and the remaining coordinates as a point in a disk. -/
def prism {Z : Type*} [TopologicalSpace Z] {n : ℕ} (e : (I^(Fin n)) ≃ₜ Z) :
    (I^(Fin (n+1))) ≃ₜ Z × I where
  toFun c := (e (fun j => c j.succ), c 0)
  invFun p := cubeCons p.2 (e.symm p.1)
  left_inv c := by
    simp only [Homeomorph.symm_apply_apply]
    exact funext (Fin.cases rfl (fun _ => rfl))
  right_inv p := Prod.ext (e.apply_symm_apply _) rfl
  continuous_toFun := (e.continuous.comp (continuous_pi fun j => continuous_apply j.succ)).prodMk
    (continuous_apply 0)
  continuous_invFun := (continuous_cubeCons n).comp
    (continuous_snd.prodMk (e.symm.continuous.comp continuous_fst))

end Cube.Relative

namespace Convexity.StdSimplex

open Cube.Relative

/-- Maps from a simplex to a contractible space that agree on the boundary
are homotopic relative to it. -/
theorem homotopicRel_of_eqOn_boundary [ContractibleSpace Y] {n : ℕ}
    (f f' : C(StdSimplex ℝ (Fin (n + 1)), Y))
    (h : ∀ x, (∃ i, x i = 0) → f x = f' x) :
    f.HomotopicRel f' {x | ∃ i, x i = 0} := by
  classical
  let S : Set (StdSimplex ℝ (Fin (n + 1)) × I) :=
    {p | (∃ a, p.1.1 a = 0) ∨ p.2 = 0 ∨ p.2 = 1}
  let φ : S → Y := fun p => if p.1.2 = 1 then f' p.1.1 else f p.1.1
  have hA : IsClosed {p : S | p.1.2 = 1} :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hB : IsClosed {p : S | (∃ a, p.1.1.1 a = 0) ∨ p.1.2 = 0} := by
    rw [show {p : S | (∃ a, p.1.1.1 a = 0) ∨ p.1.2 = 0} =
      (⋃ a, {p : S | p.1.1.1 a = 0}) ∪ {p : S | p.1.2 = 0} by ext; simp]
    refine IsClosed.union ?_
      (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
    exact isClosed_iUnion_of_finite fun a => isClosed_eq ((continuous_weights_apply ℝ a).comp
      (continuous_fst.comp continuous_subtype_val)) continuous_const
  have hφ : Continuous φ := by
    rw [← continuousOn_univ, ← show {p : S | p.1.2 = 1} ∪
        {p : S | (∃ a, p.1.1.1 a = 0) ∨ p.1.2 = 0} = univ from eq_univ_of_forall fun p => by
      rcases p.2 with e | e | e
      exacts [Or.inr (Or.inl e), Or.inr (Or.inr e), Or.inl e]]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact (f'.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
        fun p hp => ite_eq_left hp
    · refine (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn.congr
        fun p hp => ?_
      simp only [φ]
      split_ifs with h1
      · rcases hp with e | e
        · exact (h _ e).symm
        · exact absurd (congrArg Subtype.val (e.symm.trans h1)) zero_ne_one
      · rfl
  obtain ⟨g, hg⟩ := extend_of_contractible (prism (cubeHomeomorph n)) S
    (fun p => by
      change ((∃ a, cubeHomeomorph n (fun j => p j.succ) a = 0) ∨ p 0 = 0 ∨ p 0 = 1) ↔ _
      rw [exists_cubeHomeomorph_eq_zero_iff, mem_boundary_succ_iff, or_comm]) ⟨φ, hφ⟩
  refine ⟨{
    toFun := fun z => g (z.2, z.1)
    continuous_toFun := g.continuous.comp continuous_swap
    map_zero_left := fun x => (hg ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans
      (ite_eq_right fun e => zero_ne_one (congrArg Subtype.val e))
    map_one_left := fun x => (hg ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (ite_eq_left rfl)
    prop' := fun t x hx => ?_ }⟩
  refine (hg ⟨(x, t), Or.inl hx⟩).trans ?_
  change (if t = 1 then f' x else f x) = f x
  split_ifs
  exacts [(h x hx).symm, rfl]

end Convexity.StdSimplex
