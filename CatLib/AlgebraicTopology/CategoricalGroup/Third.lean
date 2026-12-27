/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Cochain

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


private theorem sameFrame {y : D.Simplex (Fin 5)}
    (h : ∀ i, (y.face i).toFrame = (Simplex.const v _).toFrame) :
    y.toFrame = (Simplex.const v _).toFrame := by
  refine SimplexFrame.ext' (funext fun i => funext fun j => funext fun p => ?_)
    fun {i j l} p q => ?_
  · obtain ⟨u,i',j',-,-,rfl,rfl,-,-⟩ := Simplex.exists_lifts (n := 0) i j j j
    exact congrArg (fun w : SimplexFrame S (Fin 4) =>
      w.edge i' j' (Fin.succAbove_le_succAbove_iff.1 p)) (h u)
  · obtain ⟨u,i',j',l',-,rfl,rfl,rfl,-⟩ := Simplex.exists_lifts (n := 0) i j l l
    exact PartialSimplex.heq_frame_triangle (h u) (Fin.succAbove_le_succAbove_iff.1 p)
      (Fin.succAbove_le_succAbove_iff.1 q)

/-- Multiplication on 3-spheres is the scalar pentagon on the five faces. -/
theorem tetrahedronValue_mul {y : D.Simplex (Fin 5)}
    (h₀ : y.face 0 = Simplex.const v _) (h₁ : y.face 1 = Simplex.const v _)
    (h₂ : (y.face 2).IsSphere v) (h₃ : (y.face 3).IsSphere v) (h₄ : (y.face 4).IsSphere v) :
    tetrahedronValue h₄ * tetrahedronValue h₂ = tetrahedronValue h₃ := by
  have h : ∀ i, (y.face i).toFrame = (Simplex.const v _).toFrame := by
    intro i
    fin_cases i
    · exact congrArg Simplex.toFrame h₀
    · exact congrArg Simplex.toFrame h₁
    · exact h₂.frame_eq
    · exact h₃.frame_eq
    · exact h₄.frame_eq
  obtain ⟨β,hβ⟩ := PreSimplex.exists_eq_rescale (sameFrame h).symm
  have H (i : Fin 5) : (y.face i).toPre = (Simplex.const v _).toPre.rescale
      (fun a b c d => β (i.succAbove a) (i.succAbove b) (i.succAbove c) (i.succAbove d)) :=
    congrArg (fun w => PreSimplex.pullback w (SimplexCategory.δ i).toOrderHom) hβ
  have z₀ : β 1 2 3 4 = 1 :=
    rescale_const_one ((congrArg Simplex.toPre h₀.symm).trans (H 0))
  have z₁ : β 0 2 3 4 = 1 :=
    rescale_const_one ((congrArg Simplex.toPre h₁.symm).trans (H 1))
  have p : D.defect y.toPre 0 1 2 3 4 = 1 :=
    y.pentagon (by decide) (by decide) (by decide) (by decide)
  have p₀ : D.defect (Simplex.const v (Fin 5)).toPre 0 1 2 3 4 = 1 :=
    (Simplex.const v (Fin 5)).pentagon (by decide) (by decide) (by decide) (by decide)
  change y.toPre = (Simplex.const v (Fin 5)).toPre.rescale β at hβ
  rw [hβ, D.rescale _ _ (i := 0) (j := 1) (l := 2) (m := 3) (n := 4)
    (by decide) (by decide) (by decide) (by decide), p₀, one_mul, div_eq_one,
    z₀, z₁, one_mul, one_mul] at p
  rw [tetrahedronValue_eq h₄ (H 4), tetrahedronValue_eq h₂ (H 2), tetrahedronValue_eq h₃ (H 3),
    mul_comm]
  exact p.symm

/-- The value of a cochain concentrated on the tuple `0, 1, 2, 3`. -/
def topUnit (r : A) (i j l m : Fin 4) : A :=
  if i < j ∧ j < l ∧ l < m then r else 1

theorem topUnit_cocycle (r : A) {i j l m n : Fin 4} (p : i ≤ j) (q : j ≤ l) (u : l ≤ m)
    (s : m ≤ n) :
    topUnit r i l m n * topUnit r i j l n =
      topUnit r i j l m * topUnit r i j m n * topUnit r j l m n := by
  have h : i = j ∨ j = l ∨ l = m ∨ m = n := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp [topUnit]


def scalarSphere (v : D.Simplex (Fin 1)) (a : A) : D.Simplex (Fin 4) where
  toPreSimplex := (Simplex.const v _).toPre.rescale (topUnit a)
  pentagon := by
    intro i j l m n p q r s
    rw [D.rescale _ _ p q r s, (Simplex.const v (Fin 4)).pentagon p q r s, one_mul, div_eq_one,
      topUnit_cocycle a p q r s]
    ac_rfl

theorem isSphere_scalarSphere (v : D.Simplex (Fin 1)) (a : A) : (scalarSphere v a).IsSphere v := by
  intro i
  let f := (SimplexCategory.δ i).toOrderHom
  refine Simplex.toPre_injective (D := D) (ι := Fin 3) ?_
  refine PreSimplex.ext' rfl fun {j l m n} p q r => heq_of_eq ?_
  change S.act (topUnit a (f j) (f l) (f m) (f n)) _ = _
  have h : j = l ∨ l = m ∨ m = n := by omega
  rcases h with rfl | rfl | rfl <;> simp [topUnit, S.act_one] <;> rfl

theorem exists_tetrahedronValue_eq (v : D.Simplex (Fin 1)) (a : A) :
    ∃ (x : D.Simplex (Fin 4)) (hx : x.IsSphere v), tetrahedronValue hx = a := by
  refine ⟨scalarSphere v a, isSphere_scalarSphere v a, ?_⟩
  exact tetrahedronValue_eq (β := topUnit a) (isSphere_scalarSphere v a) rfl

theorem eq_const_of_tetrahedronValue_eq_one {x : D.Simplex (Fin 4)}
    (hx : x.IsSphere v) (h : tetrahedronValue hx = 1) : x = Simplex.const v _ := by
  obtain ⟨β,hβ⟩ := PreSimplex.exists_eq_rescale (Simplex.IsSphere.frame_eq hx).symm
  rw [tetrahedronValue_eq hx hβ] at h
  refine Simplex.toPre_injective (PreSimplex.ext' hx.frame_eq fun {i j l m} p q r => ?_)
  by_cases ht : i < j ∧ j < l ∧ l < m
  · obtain ⟨rfl,rfl,rfl,rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 := by omega
    change HEq (x.toPreSimplex.tetrahedron p q r) _
    rw [hβ]
    refine heq_of_eq ?_
    change S.act (β 0 1 2 3) _ = _
    rw [h, S.act_one]
  · obtain ⟨u, i', j', l', m', rfl, rfl, rfl, rfl⟩ :
        ∃ (u : Fin 4) (i' j' l' m' : Fin 3), u.succAbove i' = i ∧ u.succAbove j' = j ∧
          u.succAbove l' = l ∧ u.succAbove m' = m := by
      obtain ⟨u, a, b, c, ha, hb, hc⟩ : ∃ (u : Fin 4) (a b c : Fin 3),
          u.succAbove a = i ∧ u.succAbove b = (if j = i then l else j) ∧ u.succAbove c = m :=
        exists_lifts_tetrahedron _ _ _
      by_cases hji : j = i
      · rw [ite_eq_left hji] at hb
        exact ⟨u, a, a, b, c, ha, ha.trans hji.symm, hb, hc⟩
      · rw [ite_eq_right hji] at hb
        obtain hl | hl : l = j ∨ l = m := by omega
        · exact ⟨u, a, b, b, c, ha, hb, hb.trans hl.symm, hc⟩
        · exact ⟨u, a, b, c, c, ha, hb, hc.trans hl.symm, hc⟩
    exact PartialSimplex.heq_tetrahedron (hx u) (Fin.succAbove_le_succAbove_iff.1 p)
      (Fin.succAbove_le_succAbove_iff.1 q) (Fin.succAbove_le_succAbove_iff.1 r)

/-- **A 3-sphere with scalar one bounds.** -/
theorem exists_face_eq_of_tetrahedronValue_eq_one {x : D.Simplex (Fin 4)}
    (hx : x.IsSphere v) (h : tetrahedronValue hx = 1) :
    ∃ y : D.Simplex (Fin 5), y.face 4 = x ∧ ∀ i ≠ 4, y.face i = Simplex.const v _ :=
  ⟨Simplex.const v _, (eq_const_of_tetrahedronValue_eq_one hx h).symm, fun _ _ => rfl⟩

/-- Third homotopy is the group acting on the chosen reassociations. -/
theorem third (v : D.Simplex (Fin 1)) :
    Nonempty (HomotopyGroup.Pi 3 (SSet.toTop.obj D.nerve)
      (SSet.realizationPoint (X := D.nerve) v) ≃* A) := by
  have := D.kanComplex
  exact SSet.nonempty_pi_mulEquiv (X := D.nerve) (n := 2) (v := v)
    (fun s => tetrahedronValue (D := D) s.2)
    (fun r => by
      obtain ⟨x, hx, rfl⟩ := exists_tetrahedronValue_eq v r
      exact ⟨⟨x, hx⟩, rfl⟩)
    (fun y hfirst ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c, hc'⟩ ha hb hc => by
      subst ha hb hc
      exact tetrahedronValue_mul (D := D) (v := v) (hfirst 0 (by decide)) (hfirst 1 (by decide)) hb' hc' ha')
    fun s hs => exists_face_eq_of_tetrahedronValue_eq_one (D := D) s.2 hs
end Pentagon
end CatLib.CategoricalGroup
