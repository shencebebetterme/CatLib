/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.SphereAutomorphism

@[expose] public section

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]
variable {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

open Simplicial Opposite

namespace Pentagon

variable {v : D.Simplex (Fin 1)}

variable {E : C} {L₀ : S.Pairing E E E}

theorem nonempty_cell_of_heq {c : S.Pairing E E E}
    {M₁ M₂ M₃ MP MQ T : C}
    {cP : S.Pairing M₁ M₂ MP}
    {cX : S.Pairing MP M₃ T}
    {cQ : S.Pairing M₂ M₃ MQ}
    {cY : S.Pairing M₁ MQ T}
    (e₁ : M₁ = E) (e₂ : M₂ = E) (e₃ : M₃ = E) (e₄ : MP = E) (e₅ : MQ = E) (e₆ : T = E)
    (hP : HEq cP c) (hX : HEq cX L₀) (hQ : HEq cQ L₀) (hY : HEq cY L₀)
    (a : Nonempty (S.Cell c L₀ L₀ L₀)) : Nonempty (S.Cell cP cX cQ cY) := by
  subst e₁ e₂ e₃ e₄ e₅ e₆
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hX
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hY
  exact a

/-- Three vertices of a tetrahedron lie in a face. -/
theorem exists_lifts_tetrahedron (i j l : Fin 4) :
    ∃ (u : Fin 4) (i' j' l' : Fin 3),
      u.succAbove i' = i ∧ u.succAbove j' = j ∧ u.succAbove l' = l := by
  revert i j l
  decide

/-- **Every automorphism of the unit is the value of a 2-sphere.** -/
theorem exists_triangleValue_eq (v : D.Simplex (Fin 1)) (g : Aut (v.edge 0 0 le_rfl)) :
    ∃ (x : D.Simplex (Fin 3)) (hx : x.IsSphere v), triangleValue hx = g := by
  obtain ⟨c, rfl⟩ := exists_sphereAut_eq
    (v.triangle (le_refl 0) (le_refl 0)) g
  obtain ⟨z, hz, -, ht⟩ := exists_extends_fin (Q := degenerateBoundary v 1) (by norm_num)
    (hasVertices_degenerateBoundary v 1) (fun _ _ _ => v.edge 0 0 le_rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ => c)
    (fun _ _ _ {i j l m} p q r _ => by omega)
  refine ⟨z, face_eq_of_extends_degenerateBoundary hz, ?_⟩
  refine congrArg (sphereAut _) (eq_of_heq ((castComposite_heq ..).trans ?_))
  refine ht (i := 0) (j := 1) (l := 2) (by decide) (by decide) fun ⟨u, hu⟩ => hu u ?_
  fin_cases u <;> rfl

/-- **A 2-sphere with trivial automorphism bounds.** -/
theorem exists_face_eq_of_triangleValue_eq_one {x : D.Simplex (Fin 3)}
    (hx : x.IsSphere v) (h : triangleValue hx = 1) :
    ∃ y : D.Simplex (Fin 4), y.face 3 = x ∧ ∀ i ≠ 3, y.face i = Simplex.const v _ := by
  have hA := nonempty_cell_of_sphereAut_eq_one _ _
    (v.tetrahedron (le_refl 0) (le_refl 0) (le_refl 0)) h
  have htri : ∀ {i j l : Fin 4} (p : i ≤ j) (q : j ≤ l),
      (sphereCap x hx).Mem (tripleMap p q) := fun {i j l} p q => by
    obtain ⟨u, i', j', l', rfl, rfl, rfl⟩ := exists_lifts_tetrahedron i j l
    exact ⟨u, fun a => by fin_cases a <;> exact Fin.succAbove_ne u _⟩
  have he : (sphereCap x hx).EdgesExtend fun _ _ _ => v.edge 0 0 le_rfl := by
    intro n f _ i j p
    by_cases hl : ∀ a, f a ≠ Fin.last 3
    · refine (Simplex.edge_congr (dite_eq_left hl) p).trans ?_
      obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {(f i).castPred (hl i), (f j).castPred (hl j)}) (t := (Finset.univ : Finset (Fin 3)))
        (lt_of_le_of_lt Finset.card_le_two (by simp))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      exact hx.edge_eq _ (Ne.symm hw.2.1) (Ne.symm hw.2.2)
    · exact Simplex.edge_congr (dite_eq_right hl) p
  refine (exists_extends_fin (Q := sphereCap x hx) (N := 4) (by norm_num)
    (hasVertices_sphereCap hx) (fun _ _ _ => v.edge 0 0 le_rfl) (fun f => he f)
    (fun p q hm => absurd (htri p.le q.le) hm) ?_).elim
    fun z hz => ⟨z, face_eq_of_extends_sphereCap hz.1⟩
  intro y hy hye i j l m p q r _
  obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 := by omega
  have hf : ∀ u, y.pullback (SimplexCategory.δ u).toOrderHom = _ := fun u =>
    hy (SimplexCategory.δ u).toOrderHom ⟨u, Fin.succAbove_ne u⟩
  have hd : ∀ u ≠ Fin.last 3, y.pullback (SimplexCategory.δ u).toOrderHom =
      (Simplex.const v (Fin 3)).toFrame := fun u hu =>
    (hf u).trans (congrArg Simplex.toFrame (sphereCap_simplex_of_ne hx hu _))
  have hl : y.pullback (SimplexCategory.δ (Fin.last 3)).toOrderHom = x.toFrame :=
    (hf _).trans (congrArg Simplex.toFrame (sphereCap_simplex_last hx _))
  have hE : ∀ (a b : Fin 4) (p : a ≤ b), y.edge a b p = v.edge 0 0 le_rfl := fun a b p => by
    rw [hye]
  exact nonempty_cell_of_heq (hE ..) (hE ..) (hE ..) (hE ..) (hE ..) (hE ..)
    ((PartialSimplex.heq_frame_triangle hl (i := 0) (j := 1) (l := 2) (by decide) (by decide)).trans
      (castComposite_heq ..).symm)
    (PartialSimplex.heq_frame_triangle (hd 1 (by decide)) (i := 0) (j := 1) (l := 2) (by decide)
      (by decide))
    (PartialSimplex.heq_frame_triangle (hd 0 (by decide)) (i := 0) (j := 1) (l := 2) (by decide)
      (by decide))
    (PartialSimplex.heq_frame_triangle (hd 2 (by decide)) (i := 0) (j := 1) (l := 2) (by decide)
      (by decide)) hA

/-- Multiplication of 2-spheres computes composition of automorphisms of the unit. -/
theorem second (v : D.Simplex (Fin 1)) :
    Nonempty (HomotopyGroup.Pi 2 (SSet.toTop.obj D.nerve)
      (SSet.realizationPoint (X := D.nerve) v) ≃* Aut (𝟙_ C)) := by
  have := D.kanComplex
  refine Nonempty.map (fun e => MulEquiv.trans e (Aut.autMulEquivOfIso (v.toFrame.unitIso 0))) ?_
  exact SSet.nonempty_pi_mulEquiv (X := D.nerve) (n := 1) (v := v)
    (fun s => triangleValue (D := D) s.2)
    (fun g => by
      obtain ⟨x, hx, rfl⟩ := exists_triangleValue_eq v g
      exact ⟨⟨x, hx⟩, rfl⟩)
    (fun y hfirst ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c, hc'⟩ ha hb hc => by
      subst ha hb hc
      exact triangleValue_mul (D := D) (v := v) (hfirst 0 (by decide)) hb' hc' ha')
    fun s hs => exists_face_eq_of_triangleValue_eq_one (D := D) s.2 hs

end Pentagon
end CatLib.CategoricalGroup
