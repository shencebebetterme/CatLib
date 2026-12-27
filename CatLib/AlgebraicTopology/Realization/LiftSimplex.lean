/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.Realization.Point
public import CatLib.HigherCategory.SimplicialSet.BoundaryColimits
public import CatLib.Topology.Simplex.Homotopy
public import CatLib.Topology.Simplex.Horn

@[expose] public section

/-!
# Lifting a map of a simplex into a realisation

Let `p : E ⟶ X` be a map of simplicial sets whose realisation is a Serre fibration and `f` a map
of the simplex into `|X|` which is simplicial on the boundary.

* `SSet.exists_lift_simplexMap`: `f` lifts to a map that is simplicial on the horn at the vertex `0`.
* `SSet.exists_simplex_homotopicRel_of_lift`: if the lift is homotopic, over `|X|`, to a simplex
  on the face `0`, `E` has all fillers and `|E|` is weakly contractible, then `f` is homotopic
  relative to the boundary to a simplex.
-/

noncomputable section

open Convexity
open scoped Convexity.StdSimplex

universe u

open CategoryTheory Simplicial Opposite Set
open scoped unitInterval

namespace SSet

variable {E X : SSet.{u}}

/-- The characteristic map of a face. -/
theorem simplexMap_δ {n : ℕ} (s : X _⦋n + 1⦌) (i : Fin (n + 2))
    (t : StdSimplex ℝ (Fin (n + 1))) :
    simplexMap (X.δ i s) t = simplexMap s (StdSimplex.map i.succAbove t) :=
  simplexMap_map (SimplexCategory.δ i) s t

/-- A map of the simplex that is simplicial on the faces other than the one opposite to `0` lifts
to a map that is the given lift there. -/
theorem exists_lift_simplexMap (p : E ⟶ X)
    (hp : ContinuousMap.IsSerreFibration (SSet.toTop.map p).hom) {n : ℕ}
    (τ : E _⦋n + 1⦌) (f : C(StdSimplex ℝ (Fin (n + 2)), SSet.toTop.obj X))
    (hf : ∀ i, i ≠ 0 → ∀ t, f (StdSimplex.map i.succAbove t) =
      simplexMap (X.δ i (p.app _ τ)) t) :
    ∃ F : C(StdSimplex ℝ (Fin (n + 2)), SSet.toTop.obj E),
      (∀ x, (∃ i, i ≠ 0 ∧ x.1 i = 0) → F x = simplexMap τ x) ∧
        (SSet.toTop.map p).hom.comp F = f := by
  obtain ⟨F, hF, hpF⟩ := StdSimplex.exists_lift_rel_horn hp f
    ((simplexMap τ).comp ⟨Subtype.val, continuous_subtype_val⟩) fun x => by
      obtain ⟨i, hi, hx⟩ := x.2
      obtain ⟨t, ht⟩ := SimplexCube.exists_map_succAbove_eq i x.1 hx
      change SSet.toTop.map p (simplexMap τ x.1) = f x.1
      rw [← ht, hf i hi, toTop_map_simplexMap, simplexMap_δ]
  exact ⟨F, fun x hx => hF ⟨x, hx⟩, hpF⟩

/-- A lift of a map of the simplex, simplicial on the horn at `0` and homotopic on the face `0`,
relative to its boundary and over the base, to a simplex, gives a simplex homotopic to the map. -/
theorem exists_simplex_homotopicRel_of_lift (p : E ⟶ X) [ContractibleSpace (SSet.toTop.obj E)]
    (hfill : ∀ (m : ℕ) (g : (∂Δ[m + 1] : SSet.{u}) ⟶ E), ∃ s, ∂Δ[m + 1].ι ≫ s = g) {n : ℕ}
    (τ : E _⦋n + 1⦌) (F : C(StdSimplex ℝ (Fin (n + 2)), SSet.toTop.obj E))
    (hF : ∀ x, (∃ i, i ≠ 0 ∧ x.1 i = 0) → F x = simplexMap τ x)
    (e : E _⦋n⦌) (he : ∂Δ[n].ι ≫ yonedaEquiv.symm e = ∂Δ[n].ι ≫ yonedaEquiv.symm (E.δ 0 τ))
    (K : (F.comp ⟨StdSimplex.map (Fin.succAbove 0),
        StdSimplex.continuous_map ℝ _⟩).HomotopyRel (simplexMap e) {x | ∃ j, x.1 j = 0})
    (hK : ∀ z, SSet.toTop.map p (K z) =
      SSet.toTop.map p (F (StdSimplex.map (Fin.succAbove 0) z.2))) :
    ∃ ρ : X _⦋n + 1⦌, X.δ 0 ρ = p.app _ e ∧
      (∀ i, i ≠ 0 → X.δ i ρ = X.δ i (p.app _ τ)) ∧
      ((SSet.toTop.map p).hom.comp F).HomotopicRel (simplexMap ρ) {x | ∃ i, x.1 i = 0} := by
  classical
  -- the boundary of a lift with the new face
  let y : Fin (n + 2) → E _⦋n⦌ := Function.update (fun i => E.δ i τ) 0 e
  obtain ⟨s, hs⟩ : ∃ s : E _⦋n + 1⦌, ∀ i, E.δ i s = y i := by
    have hy : ∃ g : (∂Δ[n + 1] : SSet.{u}) ⟶ E, ∀ i, boundary.ι i ≫ g = yonedaEquiv.symm (y i) := by
      cases n with
      | zero => exact boundary.exists_desc_one fun i => yonedaEquiv.symm (y i)
      | succ m =>
        refine boundary.exists_desc _ fun j k hjk => ?_
        apply yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hyδ : ∀ (l : Fin (m + 2)) (i : Fin (m + 3)), E.δ l (y i) = E.δ l (E.δ i τ) := by
          intro l i
          by_cases hi : i = 0
          · subst hi
            simp only [y, Function.update_self]
            have := congrArg (fun φ => yonedaEquiv (boundary.ι l ≫ φ)) he
            simpa only [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp,
              Equiv.apply_symm_apply] using this
          · simp only [y, Function.update_of_ne hi]
        rw [hyδ, hyδ]
        have h := E.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk)) (j := k)
          (by rwa [Fin.castSucc_castPred])
        simp only [Fin.castSucc_castPred] at h
        exact (ConcreteCategory.congr_hom h τ).symm
    obtain ⟨g, hg⟩ := hy
    obtain ⟨φ, hφ⟩ := hfill n g
    refine ⟨yonedaEquiv φ, fun i => ?_⟩
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, hφ, hg, Equiv.apply_symm_apply]
  have hδ0 : E.δ 0 s = e := (hs 0).trans (Function.update_self ..)
  have hδ : ∀ i, i ≠ 0 → E.δ i s = E.δ i τ := fun i hi =>
    (hs i).trans (Function.update_of_ne hi ..)
  -- the homotopy of the lift
  let S : Set (StdSimplex ℝ (Fin (n + 2))) := {x | ∃ i, x.1 i = 0}
  let A : Set (S × I) := {z | z.1.1.1 0 = 0}
  let B : Set (S × I) := {z | ∃ i, i ≠ 0 ∧ z.1.1.1 i = 0}
  let back : A → StdSimplex ℝ (Fin (n + 1)) := fun z =>
    StdSimplex.ofFn (fun j => z.1.1.1 j.succ) (fun _ => z.1.1.1.nonneg _) (by
      have := z.1.1.1.total_of_fintype
      rwa [Fin.sum_univ_succ, show z.1.1.1.1 0 = 0 from z.2, zero_add] at this)
  have hback : Continuous back := by
    refine (StdSimplex.continuous_into_iff _).2 fun j => ?_
    exact (StdSimplex.continuous_weights_apply ℝ j.succ).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hzero : ∀ z : A, StdSimplex.map (Fin.succAbove 0) (back z) = z.1.1.1 := fun z => by
    obtain ⟨t, ht⟩ := SimplexCube.exists_map_succAbove_eq 0 z.1.1.1 z.2
    conv_rhs => rw [← ht]
    refine congrArg _ (StdSimplex.ext_fun (funext fun j => ?_))
    change z.1.1.1.1 j.succ = t.1 j
    rw [← ht, ← Fin.succAbove_zero_apply, SimplexCube.map_succAbove_succAbove]
  let h : S × I → SSet.toTop.obj E := fun z =>
    if hz : z.1.1.1 0 = 0 then K (z.2, back ⟨z, hz⟩) else F z.1.1
  have hB : ∀ z ∈ B, h z = F z.1.1 := fun z ⟨i, hi, hzi⟩ => by
    simp only [h]
    split_ifs with hz
    · rw [K.eq_fst]
      · exact congrArg F (hzero ⟨z, hz⟩)
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
        exact ⟨j, hzi⟩
    · rfl
  have hcont : Continuous h := by
    rw [← continuousOn_univ, ← show A ∪ B = univ from eq_univ_of_forall fun z => by
      obtain ⟨i, hi⟩ := z.1.2
      by_cases h0 : i = 0
      · subst h0; exact Or.inl hi
      · exact Or.inr ⟨i, h0, hi⟩]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq ?_ continuous_const) ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (K.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
        hback)).congr fun z => ?_
      rw [Set.domRestrict_apply]
      simp only [h]
      rw [dite_eq_left (show z.1.1.1.1 0 = 0 from z.2)]
      rfl
    · exact (F.continuous.comp (continuous_subtype_val.comp continuous_fst)).continuousOn.congr hB
    · exact (StdSimplex.continuous_weights_apply ℝ (0 : Fin (n + 2))).comp
        (continuous_subtype_val.comp continuous_fst)
    · rw [show B = ⋃ i : Fin (n + 2), ⋃ _ : i ≠ 0, ({z | z.1.1.1 i = 0} : Set (S × I)) by ext; simp [B]]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
        isClosed_eq ((StdSimplex.continuous_weights_apply ℝ i).comp
          (continuous_subtype_val.comp continuous_fst)) continuous_const
  have hP : ∀ z, SSet.toTop.map p (h z) = SSet.toTop.map p (F z.1.1) := fun z => by
    simp only [h]
    split_ifs with hz
    · rw [hK]
      exact congrArg (fun x => SSet.toTop.map p (F x)) (hzero ⟨z, hz⟩)
    · rfl
  obtain ⟨G, hG0, hG⟩ := Cube.Relative.exists_homotopy_extend
    (StdSimplex.cubeHomeomorph (n+1)) S (StdSimplex.exists_cubeHomeomorph_eq_zero_iff _) F ⟨h, hcont⟩ fun x => by
    change h (x, 0) = F x.1
    simp only [h]
    split_ifs with hz
    · exact (K.apply_zero _).trans (congrArg F (hzero ⟨(x, 0), hz⟩))
    · rfl
  -- the end of the homotopy is the filler on the boundary
  let F₁ : C(StdSimplex ℝ (Fin (n + 2)), SSet.toTop.obj E) :=
    G.comp ⟨fun x => (x, 1), by fun_prop⟩
  obtain ⟨L⟩ := StdSimplex.homotopicRel_of_eqOn_boundary F₁ (simplexMap s) fun x hx => by
    change G (x, 1) = _
    rw [hG ⟨x, hx⟩ 1]
    change h (⟨x, hx⟩, 1) = _
    by_cases hz : x.1 0 = 0
    · simp only [h]
      rw [dite_eq_left hz, K.apply_one, ← hδ0, simplexMap_δ]
      exact congrArg _ (hzero ⟨(⟨x, hx⟩, 1), hz⟩)
    · obtain ⟨i, hi⟩ := hx
      have hi0 : i ≠ 0 := fun e => hz (e ▸ hi)
      rw [hB _ ⟨i, hi0, hi⟩]
      rw [hF x ⟨i, hi0, hi⟩]
      obtain ⟨t, rfl⟩ := SimplexCube.exists_map_succAbove_eq i x hi
      rw [← simplexMap_δ, ← simplexMap_δ, hδ i hi0]
  refine ⟨p.app _ s, ?_, fun i hi => ?_, ⟨ContinuousMap.HomotopyRel.trans
    (f₁ := (SSet.toTop.map p).hom.comp F₁) {
      toFun := fun z => SSet.toTop.map p (G (z.2, z.1))
      continuous_toFun := (SSet.toTop.map p).hom.continuous.comp
        (G.continuous.comp continuous_swap)
      map_zero_left := fun x => congrArg (SSet.toTop.map p) (hG0 x)
      map_one_left := fun x => rfl
      prop' := fun t x hx => by
        change SSet.toTop.map p (G (x, t)) = SSet.toTop.map p (F x)
        rw [hG ⟨x, hx⟩ t]
        exact hP (⟨x, hx⟩, t) } ((L.compContinuousMap (SSet.toTop.map p).hom).cast rfl ?_)⟩⟩
  · exact (NatTrans.naturality_apply p (SimplexCategory.δ (0 : Fin (n + 2))).op s).symm.trans
      (congrArg (p.app _) hδ0)
  · exact ((NatTrans.naturality_apply p (SimplexCategory.δ i).op s).symm.trans
      (congrArg (p.app _) (hδ i hi))).trans (NatTrans.naturality_apply p _ τ)
  · ext x
    exact toTop_map_simplexMap p s x

end SSet
