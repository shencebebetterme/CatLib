/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:43:44 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.MatchingEvaluation

/-! # Independence of the canonical matching morphisms -/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory PartitionDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {k : Type} [Field k] (t : k) {x : Bool} {l m : List Bool}

def Insert.slide (p : Insert x l m) : point t ⊗ placeRow t l ⟶ placeRow t m :=
  relabel (X := join (point t) (placeRow t l)) (Y := placeRow t m) p.places

theorem point_tensor {A B : Row t} (e : A ≃ B) :
    point t ◁ relabel e = relabel (X := join (point t) A) (Y := join (point t) B)
      ((Equiv.refl Unit).sumCongr e) :=
  juxtapose_relabel (A := point t) (B := point t) (Equiv.refl _) e

theorem swap_points (A : Row t) :
    exchange (point t) (point t) A =
      relabel (X := join (point t) (join (point t) A))
        (Y := join (point t) (join (point t) A)) (swapFirst A) := by
  have h : (β_ (point t) (point t)).hom ▷ A =
      relabel (X := join (join (point t) (point t)) A)
        (Y := join (join (point t) (point t)) A)
        ((Equiv.sumComm Unit Unit).sumCongr (Equiv.refl A)) :=
    juxtapose_relabel (A := join (point t) (point t)) (B := join (point t) (point t))
      (C := A) (D := A) (Equiv.sumComm _ _) (Equiv.refl A)
  rw [exchange, h, assoc_inv, assoc_hom, relabel_comp, relabel_comp]
  rfl

theorem Insert.slide_there (p : Insert x l m) (y : Bool) :
    exchange (point t) (point t) (placeRow t l) ≫ point t ◁ p.slide t =
      (p.there y).slide t := by
  rw [swap_points, slide, point_tensor, relabel_comp]
  rfl

variable (σ : Option k) (u : ∀ h : σ.isSome, σ.get h = 1)
local notation "F" => evaluatePoints t σ u

theorem Insert.eval_push (p : Insert x l m) :
    (F).map (p.push t σ) ≫ (wordIso t σ u m).hom =
      ((strandIso t σ u x).hom ⊗ₘ (wordIso t σ u l).hom) ≫ p.slide t := by
  induction p with
  | here l =>
    have h : (Insert.here (x := x) l).slide t = 𝟙 (point t ⊗ placeRow t l) := rfl
    rw [push, CategoryTheory.Functor.map_id, Category.id_comp, wordIso_cons, h, Category.comp_id]
  | there y p ih =>
    rw [push, Functor.map_comp, map_exchange, map_left, Category.assoc, wordIso_cons,
      whiskerLeft_comp_tensorHom, ih, ← tensorHom_comp_whiskerLeft, exchange_tensor_assoc,
      wordIso_cons, slide_there]

theorem attach_slide (p : Insert (dualColor σ x) l m) :
    (α_ (point t) (point t) (placeRow t l)).hom ≫ point t ◁ p.slide t =
      relabel (X := join (join (point t) (point t)) (placeRow t l))
        (Y := placeRow t (x :: m)) (attached p) := by
  rw [assoc_hom, Insert.slide, point_tensor, relabel_comp]
  rfl

theorem Matching.eval_value (a : Matching (dualColor σ) l) :
    (F).map (a.value t σ) ≫ (wordIso t σ u l).hom = a.rowMap t := by
  induction a with
  | nil =>
    rw [Matching.value, CategoryTheory.Functor.map_id, Category.id_comp]
    have e : (Matching.nil (d := dualColor σ)).pattern = graph (Equiv.refl Empty) :=
      Setoid.ext fun i => by cases i <;> contradiction
    rw [rowMap, e]
    rfl
  | @pair x l m p a ih =>
    rw [Matching.value, fork, Functor.map_comp, Functor.map_comp, map_create, map_left,
      Category.assoc, Category.assoc, wordIso_cons, whiskerLeft_comp_tensorHom,
      Insert.eval_push, ← tensorHom_comp_whiskerLeft, ← Category.assoc _ _ (_ ◁ _),
      ← Category.assoc _ _ (_ ◁ _), create_tensor, map_cup, ih,
      Category.assoc, Category.assoc, attach_slide, juxtapose_pair]
    exact (λ_ (empty t)).inv_hom_id_assoc _

/-- No relations between matching diagrams arise on specializing the
circle value, including in small positive characteristic. -/
theorem Matching.value_linearIndependent (l : List Bool)
    (v : ∀ h : σ.isSome, σ.get h = 1) :
    LinearIndependent k (Matching.value t σ (l := l)) := by
  let G := evaluatePoints t σ v
  apply LinearIndependent.of_comp ((Linear.rightComp k (G.obj (𝟙_ _)) (wordIso t σ v l).hom).comp
    (G.mapLinearMap k (X := 𝟙_ _) (Y := word t σ l)))
  change LinearIndependent k (fun a : Matching (dualColor σ) l =>
    (evaluatePoints t σ v).map (a.value t σ) ≫ (wordIso t σ v l).hom)
  simp_rw [eval_value]
  exact (Finsupp.linearIndependent_single_one (R := k) (ι := Setoid (Empty ⊕ Places l))).comp
    (pattern (d := dualColor σ) (l := l)) pattern_injective

end CatLib.OrientedBrauer
