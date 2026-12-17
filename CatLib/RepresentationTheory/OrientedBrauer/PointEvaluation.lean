/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:35:29 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.MatchingPattern
public import CatLib.RepresentationTheory.OrientedBrauer.MatchingValue
public import CatLib.RepresentationTheory.OrientedBrauer.Evaluation
public import CatLib.RepresentationTheory.PartitionDiagram.Semisimple

/-! # Realizing Brauer strands by one point of the partition category

Both orientations of the generating strand are sent to the same
self-dual singleton row. Its cup and cap are symmetric, and closing
them gives one internal block. The construction thus applies to
the general linear and orthogonal presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory PartitionDiagram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] (t : k)

def point : Row t := ⟨Unit⟩
def placeRow (l : List Bool) : Row t := ⟨Places l⟩

def pointCup : empty t ⟶ point t ⊗ point t :=
  PartitionDiagram.diagram (X := empty t) (Y := join (point t) (point t)) (cup Unit)
def pointCap : point t ⊗ point t ⟶ empty t :=
  PartitionDiagram.diagram (X := join (point t) (point t)) (Y := empty t) (cap Unit)

theorem cup_swap : pointCup t ≫ (β_ (point t) (point t)).hom = pointCup t := by
  have h : pointCup t ≫ (β_ (point t) (point t)).hom =
      relabel (Equiv.refl (empty t)) ≫ pointCup t := by
    refine diagram_natural (X := join (point t) (point t)) (Z := join (point t) (point t))
      (cup Unit) (cup Unit) (Equiv.refl (empty t)) (Equiv.sumComm Unit Unit) ?_
    intro n x y
    erw [matrix, matrix, respects_cup, respects_cup]
    have e : (y ∘ Equiv.sumComm Unit Unit) ∘ Sum.inl = (y ∘ Equiv.sumComm Unit Unit) ∘ Sum.inr ↔
        y ∘ Sum.inl = y ∘ Sum.inr := eq_comm
    split <;> rename_i h <;> split <;> rename_i g
    · rfl
    · exact (g (e.mp h)).elim
    · exact (h (e.mpr g)).elim
    · rfl
  simpa only [relabel_refl, Category.id_comp] using h

theorem cap_swap : (β_ (point t) (point t)).hom ≫ pointCap t = pointCap t := by
  have h : pointCap t ≫ relabel (Equiv.refl (empty t)) =
      (β_ (point t) (point t)).hom ≫ pointCap t := by
    refine diagram_natural (X := empty t) (Z := empty t) (W := join (point t) (point t)) (Y := join (point t) (point t))
      (cap Unit) (cap Unit) (Equiv.sumComm Unit Unit) (Equiv.refl (empty t)) ?_
    intro n x y
    erw [matrix, matrix, respects_cap, respects_cap]
    have e : (x ∘ Equiv.sumComm Unit Unit) ∘ Sum.inl = (x ∘ Equiv.sumComm Unit Unit) ∘ Sum.inr ↔
        x ∘ Sum.inl = x ∘ Sum.inr := eq_comm
    split <;> rename_i h <;> split <;> rename_i g
    · rfl
    · exact (g (e.mp h)).elim
    · exact (h (e.mpr g)).elim
    · rfl
  simpa only [relabel_refl, Category.comp_id] using h.symm

theorem singleton_loop : loops (cup Unit) (cap Unit) = 1 := by
  let b := boundary (cup Unit) (cap Unit)
  let x : Blocks (cup Unit) (cap Unit) := Quot.mk _ (.inr (.inl ()))
  have all (z : Blocks (cup Unit) (cap Unit)) : z = x := by
    induction z using Quot.inductionOn with
    | _ u =>
      rcases u with ((a|a)|i)
      · contradiction
      · contradiction
      · exact Quot.sound (.left (.inr i) (.inr (.inl ())) (Subsingleton.elim
          (Sum.elim id id i) ()))
  have out : x ∉ Set.range b := by rintro ⟨a|a,_⟩ <;> contradiction
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨x,out⟩, fun a => Subtype.ext (all a.val)⟩

theorem point_circle :
    pointCup t ≫ (β_ (point t) (point t)).hom ≫ pointCap t = t • 𝟙 (empty t) := by
  have e : compose (cup Unit) (cap Unit) = graph (Equiv.refl (empty t)) :=
    Setoid.ext fun i => by cases i <;> contradiction
  rw [← Category.assoc, cup_swap, pointCup, pointCap, diagram_comp, singleton_loop,
    pow_one, e]
  rfl

local instance pointPair : ExactPairing (point t) (point t) := rowPairing _

variable (σ : Option k) (unsigned : ∀ h : σ.isSome, σ.get h = 1)

/-- Forget orientations and interpret a strand by a point. -/
def evaluatePoints (unsigned : ∀ h : σ.isSome, σ.get h = 1) : Word t σ ⥤ Row t :=
  evaluate (t := t) (σ := σ) (point t) (point t) (fun _ => Iso.refl _) (point_circle t) (by
    intro h
    rw [unsigned h, one_smul, Iso.refl_hom, id_tensorHom, whiskerLeft_id, Category.id_comp]
    exact cap_swap t)

instance : (evaluatePoints t σ unsigned).Linear k := by unfold evaluatePoints; infer_instance
instance : (evaluatePoints t σ unsigned).Additive := by unfold evaluatePoints; infer_instance
instance : (evaluatePoints t σ unsigned).Monoidal := by unfold evaluatePoints; infer_instance
instance : (evaluatePoints t σ unsigned).Braided := by unfold evaluatePoints; infer_instance

end CatLib.OrientedBrauer
