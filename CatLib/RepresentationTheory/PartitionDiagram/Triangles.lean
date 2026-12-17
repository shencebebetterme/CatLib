/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:17:48 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Symmetry

/-! # The two triangle identities for partition diagrams

A cup and a cap identify the colors on their two legs. In a triangle
there is a unique coloring of the three middle rows precisely when the
two outside colors agree. This checks the partition and the absence of
an internal loop in one calculation.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {A K : Type}

def cup (A : Type) : Setoid (Empty ⊕ (A ⊕ A)) :=
  Setoid.ker (Sum.elim Empty.elim (Sum.elim id id))

def cap (A : Type) : Setoid ((A ⊕ A) ⊕ Empty) :=
  Setoid.ker (Sum.elim (Sum.elim id id) Empty.elim)

theorem respects_cup (x : Empty → K) (y : A ⊕ A → K) :
    Respects (cup A) (Sum.elim x y) ↔ y ∘ Sum.inl = y ∘ Sum.inr := by
  constructor
  · exact fun h => funext fun i => h (.inr (.inl i)) (.inr (.inr i)) rfl
  · intro e
    have h : Sum.elim x y = (y ∘ Sum.inl) ∘ Sum.elim Empty.elim (Sum.elim id id) := by
      funext i
      rcases i with (i|i|i)
      · contradiction
      · rfl
      · exact (congrFun e i).symm
    rw [h]
    exact fun _ _ r => congrArg (y ∘ Sum.inl) r

theorem respects_cap (x : A ⊕ A → K) (y : Empty → K) :
    Respects (cap A) (Sum.elim x y) ↔ x ∘ Sum.inl = x ∘ Sum.inr := by
  constructor
  · exact fun h => funext fun i => h (.inl (.inl i)) (.inl (.inr i)) rfl
  · intro e
    have h : Sum.elim x y = (x ∘ Sum.inl) ∘ Sum.elim (Sum.elim id id) Empty.elim := by
      funext i
      rcases i with ((i|i)|i)
      · rfl
      · exact (congrFun e i).symm
      · contradiction
    rw [h]
    exact fun _ _ r => congrArg (x ∘ Sum.inl) r

variable {k : Type*} [CommRing k] {t : k} {W X Y Z : Row t}

theorem zigzag (P : Setoid (W ⊕ X)) (Q : Setoid (Y ⊕ Z)) (e : X ≃ Y) (σ : W ≃ Z)
    (h : ∀ (n : ℕ) (x : W → Fin n) (y : Z → Fin n), ∃ v : Y → Fin n, ∀ w : Y → Fin n,
      (Respects P (Sum.elim x (w ∘ e)) ∧ Respects Q (Sum.elim w y)) ↔
      w = v ∧ x = y ∘ σ) :
    diagram P ≫ relabel e ≫ diagram Q = relabel σ := by
  have test (n : ℕ) : weighted n 0 P * weighted n 0 (graph e) * weighted n 0 Q =
      weighted n 0 (graph σ) := by
    have act (x : W → Fin n) (w : Y → Fin n) :
        (weighted n 0 P * weighted n 0 (graph e)) x w = matrix _ ℕ P x (w ∘ e) := by
      simp [weighted, Matrix.mul_apply, matrix_graph]
    ext x y
    obtain ⟨v,hv⟩ := h n x y
    rw [Matrix.mul_apply]
    simp only [act]
    simp only [weighted, pow_zero, one_smul, matrix_graph]
    have eq (w : Y → Fin n) : matrix _ ℕ P x (w ∘ e) * matrix _ ℕ Q w y =
        if w = v ∧ x = y ∘ σ then 1 else 0 := by
      by_cases ok : w = v ∧ x = y ∘ σ
      · obtain ⟨u,l⟩ := (hv w).mpr ok
        rw [matrix, matrix, ite_eq_left u, ite_eq_left l, ite_eq_left ok, one_mul]
      · have bad := mt (hv w).mp ok
        rw [ite_eq_right ok]
        simp only [matrix]
        split_ifs <;> first | exact (bad ⟨by assumption, by assumption⟩).elim | simp
    simp [eq, ite_and]
  simp only [weighted_mul, zero_add, add_zero] at test
  obtain ⟨a,b⟩ := detect test
  rw [← Category.assoc, relabel, relabel, diagram_comp, Linear.smul_comp, diagram_comp,
    smul_smul, ← pow_add, a, pow_zero, one_smul, b]

theorem snake_left (X : Row t) :
    (diagram (X := empty t) (Y := join X X) (cup X)) ▷ X ≫
      (α_ X X X).hom ≫ X ◁ (diagram (X := join X X) (Y := empty t) (cap X)) =
      (λ_ X).hom ≫ (ρ_ X).inv := by
  change juxtapose (diagram (X := empty t) (Y := join X X) (cup X))
      (diagram (X := X) (Y := X) (graph (Equiv.refl X))) ≫
    (α_ X X X).hom ≫ juxtapose (diagram (X := X) (Y := X) (graph (Equiv.refl X)))
      (diagram (X := join X X) (Y := empty t) (cap X)) =
      relabel (X := join (empty t) X) (Y := X) (Equiv.emptySum Empty X) ≫
      relabel (X := X) (Y := join X (empty t)) (Equiv.sumEmpty X Empty).symm
  rw [assoc_hom, juxtapose_diagram, juxtapose_diagram, relabel_comp]
  apply zigzag
  intro n x y
  let u := x ∘ Sum.inr
  refine ⟨Sum.elim u (Sum.elim u u), fun w => ?_⟩
  rw [respects_parallel, respects_parallel, respects_graph, respects_graph,
    respects_cup, respects_cap]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    change w ∘ Sum.inl = (w ∘ Sum.inr) ∘ Sum.inl at a
    change u = (w ∘ Sum.inr) ∘ Sum.inr at b
    change w ∘ Sum.inl = y ∘ Sum.inl at c
    have l := a.trans (d.trans b.symm)
    constructor
    · funext i
      rcases i with (i|i|i)
      · exact congrFun l i
      · exact congrFun (d.trans b.symm) i
      · exact congrFun b.symm i
    · funext i
      cases i with
      | inl i => exact Empty.elim i
      | inr i => exact congrFun (l.symm.trans c) i
  · rintro ⟨rfl,e⟩
    exact ⟨⟨rfl,rfl⟩,funext fun i => congrFun e (.inr i),rfl⟩

theorem snake_right (X : Row t) :
    X ◁ (diagram (X := empty t) (Y := join X X) (cup X)) ≫
      (α_ X X X).inv ≫ (diagram (X := join X X) (Y := empty t) (cap X)) ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv := by
  change juxtapose (diagram (X := X) (Y := X) (graph (Equiv.refl X)))
      (diagram (X := empty t) (Y := join X X) (cup X)) ≫
    (α_ X X X).inv ≫ juxtapose (diagram (X := join X X) (Y := empty t) (cap X))
      (diagram (X := X) (Y := X) (graph (Equiv.refl X))) =
      relabel (X := join X (empty t)) (Y := X) (Equiv.sumEmpty X Empty) ≫
      relabel (X := X) (Y := join (empty t) X) (Equiv.emptySum Empty X).symm
  rw [assoc_inv, juxtapose_diagram, juxtapose_diagram, relabel_comp]
  apply zigzag
  intro n x y
  let u := x ∘ Sum.inl
  refine ⟨Sum.elim (Sum.elim u u) u, fun w => ?_⟩
  rw [respects_parallel, respects_parallel, respects_graph, respects_graph,
    respects_cup, respects_cap]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    change u = (w ∘ Sum.inl) ∘ Sum.inl at a
    change (w ∘ Sum.inl) ∘ Sum.inr = w ∘ Sum.inr at b
    change w ∘ Sum.inr = y ∘ Sum.inr at d
    have l := a.trans (c.trans b)
    constructor
    · funext i
      rcases i with ((i|i)|i)
      · exact congrFun a.symm i
      · exact congrFun (a.trans c).symm i
      · exact congrFun l.symm i
    · funext i
      cases i with
      | inl i => exact congrFun (l.trans d) i
      | inr i => exact Empty.elim i
  · rintro ⟨rfl,e⟩
    exact ⟨⟨rfl,rfl⟩,rfl,funext fun i => congrFun e (.inl i)⟩

end CatLib.PartitionDiagram
