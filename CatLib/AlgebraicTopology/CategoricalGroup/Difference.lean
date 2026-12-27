/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:07:25 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Diagram
public import CatLib.GroupTheory.AssociatorPrism

@[expose] public section

/-! # Scalar difference of diagrams

Two systems on one frame differ by a unique scalar at each tetrahedron.
Their pentagons give a cocycle on the whole indexing category.
-/

noncomputable section
namespace CatLib.CategoricalGroup.Pentagon
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe v u w b c t r
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A] {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S} {J : Type t} [Category.{r} J]

namespace DiagramData
variable {x y : DiagramData S J}

/-- The ratios on all tetrahedra, without any normalization condition. -/
def Differs (x y : DiagramData S J)
    (z : ∀ {a b c d : J}, (a ⟶ b) → (b ⟶ c) → (c ⟶ d) → A) : Prop :=
  ∀ {a b c d : J} {f : a ⟶ b} {g : b ⟶ c} {l : c ⟶ d} {fg : a ⟶ c} {gl : b ⟶ d} {m : a ⟶ d}
    (p : f ≫ g = fg) (q : g ≫ l = gl) (r : fg ≫ l = m) (s : f ≫ gl = m),
    HEq (y.assoc p q r s) (S.act (z f g l) (x.assoc p q r s))

theorem exists_difference (e : x.toDiagramFrame = y.toDiagramFrame) :
    ∃ z, x.Differs y z := by
  obtain ⟨a, t⟩ := x
  obtain ⟨b, t'⟩ := y
  obtain rfl : a = b := e
  choose z hz using fun {i j k m : J} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ m) =>
    (S.act_transitive (t rfl rfl (Category.assoc f g h) rfl)
      (t' rfl rfl (Category.assoc f g h) rfl)).exists
  refine ⟨@z, ?_⟩
  intro i j k m f g l fg gl t₀ p q r s
  subst fg gl
  subst s
  exact heq_of_eq (hz f g l).symm

variable {z : ∀ {a b c d : J}, (a ⟶ b) → (b ⟶ c) → (c ⟶ d) → A}

open Classical in
/-- Evaluate a three-cochain on a composable part of a chain. -/
def evaluate (z : ∀ {a b c d : J}, (a ⟶ b) → (b ⟶ c) → (c ⟶ d) → A)
    {n : ℕ} (σ : ComposableArrows J n) (i j l m : Fin (n+1)) : A :=
  if h : i ≤ j ∧ j ≤ l ∧ l ≤ m then
    z (σ.map (homOfLE h.1)) (σ.map (homOfLE h.2.1)) (σ.map (homOfLE h.2.2))
  else 1

theorem evaluate_of_le {n : ℕ} (σ : ComposableArrows J n) {i j l m : Fin (n+1)}
    (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    evaluate z σ i j l m = z (σ.map (homOfLE p)) (σ.map (homOfLE q)) (σ.map (homOfLE r)) :=
  dite_eq_left ⟨p,q,r⟩

theorem onChain_eq_rescale (e : x.toDiagramFrame = y.toDiagramFrame) (h : x.Differs y z)
    {n : ℕ} (σ : ComposableArrows J n) :
    y.onChain σ = (x.onChain σ).rescale (evaluate z σ) := by
  apply PreSimplex.ext'
  · obtain ⟨a, t⟩ := x
    obtain ⟨b, t'⟩ := y
    obtain rfl : a = b := e
    rfl
  · intro i j l m p q r
    simp only [PreSimplex.rescale, evaluate_of_le σ p q r]
    exact h _ _ _ _

theorem closed (eq : x.toDiagramFrame = y.toDiagramFrame) (h : x.Differs y z)
    (hx : x.Coherent D) (hy : y.Coherent D)
    {a b c d e : J} (f : a ⟶ b) (g : b ⟶ c) (l : c ⟶ d) (k : d ⟶ e) :
    z (f ≫ g) l k * z f g (l ≫ k) = z f g l * z f (g ≫ l) k * z g l k := by
  let σ := ComposableArrows.mk₄ f g l k
  let p : (0 : Fin 5) ≤ 1 := by decide
  let q : (1 : Fin 5) ≤ 2 := by decide
  let r : (2 : Fin 5) ≤ 3 := by decide
  let s : (3 : Fin 5) ≤ 4 := by decide
  have w := D.rescale (x.onChain σ) (evaluate z σ) p q r s
  rw [← onChain_eq_rescale eq h, hx σ p q r s, hy σ p q r s, one_mul,
    evaluate_of_le σ (p.trans q) r s, evaluate_of_le σ p q (r.trans s),
    evaluate_of_le σ q r s, evaluate_of_le σ p (q.trans r) s, evaluate_of_le σ p q r] at w
  exact (div_eq_one.mp w.symm).trans (by ac_rfl)

end DiagramData

theorem Diagram.exists_difference {x y : D.Diagram J} (e : x.toDiagramFrame = y.toDiagramFrame) :
    ∃ z : CategoryThreeCocycle J A, x.Differs y.toDiagramData z.app := by
  obtain ⟨z,h⟩ := DiagramData.exists_difference (x := x.toDiagramData) (y := y.toDiagramData) e
  exact ⟨⟨@z, DiagramData.closed e h x.coherent y.coherent⟩, h⟩

end CatLib.CategoricalGroup.Pentagon
