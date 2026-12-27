/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Topology.Simplex.Cube
public import CatLib.Topology.Simplex.CubicalMap

@[expose] public section

/-! # Relative lifts over a horn

Coning the boundary-preserving parametrization of a face gives a quotient
of the cylinder. The open box maps onto the horn opposite the first face.
-/

noncomputable section

open Set Convexity Cube.Relative
open scoped Convexity.StdSimplex unitInterval Topology

namespace Convexity.StdSimplex

/-- The cone of the cube over the first vertex. -/
def coneMap (n : ℕ) : C((I^(Fin n)) × I, StdSimplex ℝ (Fin (n + 2))) :=
  SimplexCube.coneFirst.comp ⟨fun z => (z.2, cubeHomeomorph n z.1),
    continuous_snd.prodMk ((cubeHomeomorph n).continuous.comp continuous_fst)⟩

theorem coneMap_zero (n : ℕ) (z : (I^(Fin n)) × I) : (coneMap n z).1 0 = 1 - (z.2 : ℝ) :=
  rfl

theorem coneMap_succ (n : ℕ) (z : (I^(Fin n)) × I) (i : Fin (n + 1)) :
    (coneMap n z).1 i.succ = (z.2 : ℝ) * (cubeHomeomorph n z.1).1 i :=
  rfl

theorem coneMap_surjective (n : ℕ) : Function.Surjective (coneMap n) := by
  intro x
  obtain ⟨c, rfl⟩ := SimplexCube.cubeSimplex_surjective (n + 1) x
  refine ⟨((cubeHomeomorph n).symm (SimplexCube.cubeSimplex n (Fin.tail c)), c 0), ?_⟩
  rw [SimplexCube.cubeSimplex_succ]
  change SimplexCube.coneFirst (_, (cubeHomeomorph n) ((cubeHomeomorph n).symm _)) = _
  rw [Homeomorph.apply_symm_apply]

/-- A Serre fibration lifts a map of a simplex relative to the horn at the vertex `0`, the points
with a vanishing coordinate other than the one at `0`. -/
theorem exists_lift_rel_horn {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X, B)} (hp : ContinuousMap.IsSerreFibration p) {n : ℕ} (f : C(StdSimplex ℝ (Fin (n + 2)), B))
    (ℓ : C({x : StdSimplex ℝ (Fin (n + 2)) | ∃ i, i ≠ 0 ∧ x.1 i = 0}, X))
    (h : ∀ x, p (ℓ x) = f x.1) :
    ∃ g : C(StdSimplex ℝ (Fin (n + 2)), X), (∀ x, g x.1 = ℓ x) ∧ p.comp g = f := by
  classical
  have hbox : ∀ z : openBox n, ∃ i, i ≠ 0 ∧ (coneMap n z.1).1 i = 0 := fun z => by
    rcases z.2 with hz | hz
    · exact ⟨(0 : Fin (n + 1)).succ, Fin.succ_ne_zero _, by
        rw [coneMap_succ, hz, Icc.coe_zero, zero_mul]⟩
    · obtain ⟨i, hi⟩ := (exists_cubeHomeomorph_eq_zero_iff n z.1.1).2 hz
      exact ⟨i.succ, Fin.succ_ne_zero _, by rw [coneMap_succ, hi, mul_zero]⟩
  obtain ⟨L, hL, hpL⟩ := exists_lift_openBox hp n
    (ℓ.comp ⟨fun z => ⟨coneMap n z.1, hbox z⟩,
      ((coneMap n).continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (f.comp (coneMap n)) fun z => (h ⟨coneMap n z.1, hbox z⟩).symm
  have hfac : ∀ z z', coneMap n z = coneMap n z' → L z = L z' := by
    intro z z' hzz
    have hs : z.2 = z'.2 := Subtype.ext (by
      have := congrArg (fun x => x.1 0) hzz
      simp only [coneMap_zero] at this
      linarith)
    by_cases h0 : z.2 = 0
    · rw [hL ⟨z, Or.inl h0⟩, hL ⟨z', Or.inl (hs ▸ h0)⟩]
      exact congrArg ℓ (Subtype.ext hzz)
    · refine congrArg L (Prod.ext ((cubeHomeomorph n).injective
        (ext_fun (funext fun i => ?_))) hs)
      have := congrArg (fun x => x.1 i.succ) hzz
      simp only [coneMap_succ, ← hs] at this
      exact mul_left_cancel₀ (fun e => h0 (Subtype.ext e)) this
  let g : C(StdSimplex ℝ (Fin (n + 2)), X) :=
    (((coneMap n).continuous.isClosedMap).isQuotientMap (coneMap n).continuous
      (coneMap_surjective n)).lift L fun z z' e => hfac z z' e
  have hg : ∀ z, g (coneMap n z) = L z := fun z => by
    change (g.comp (coneMap n)) z = L z
    rw [show g.comp (coneMap n) = L from Topology.IsQuotientMap.lift_comp _ _ _]
  refine ⟨g, fun x => ?_, ContinuousMap.ext fun x => ?_⟩
  · obtain ⟨z, hz⟩ := coneMap_surjective n x.1
    obtain ⟨i, hi, hxi⟩ := x.2
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    have hzb : z ∈ openBox n := by
      rw [← hz, coneMap_succ] at hxi
      rcases mul_eq_zero.1 hxi with e | e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr ((exists_cubeHomeomorph_eq_zero_iff n z.1).1 ⟨j, e⟩)
    rw [← hz, hg, hL ⟨z, hzb⟩]
    exact congrArg ℓ (Subtype.ext hz)
  · obtain ⟨z, rfl⟩ := coneMap_surjective n x
    change p (g (coneMap n z)) = _
    rw [hg]
    exact DFunLike.congr_fun hpL z

end Convexity.StdSimplex
