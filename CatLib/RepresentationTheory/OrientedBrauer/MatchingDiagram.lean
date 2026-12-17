/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:40:30 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.PointEvaluation

/-! # Inserting a pair in a matching diagram

Adding two new leftmost vertices joined by a cup and sliding the second
one into place gives exactly the partition of the new matching.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory PartitionDiagram
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {d : Bool → Bool} {x : Bool} {l m : List Bool}
    (p : Insert (d x) l m) (a : Matching d l)

def attached : ((Unit ⊕ Unit) ⊕ Places l) ≃ Places (x :: m) :=
  (Equiv.sumAssoc Unit Unit (Places l)).trans ((Equiv.refl _).sumCongr p.places)

theorem respects_pair {K : Type} (u : Empty → K) (v : Places (x :: m) → K) :
    Respects (Matching.pair x p a).pattern (Sum.elim u v) ↔
      v (.inl ()) = v (.inr p.partner) ∧
        Respects a.pattern (Sum.elim u fun j => v (.inr (p.places (.inr j)))) := by
  let b := Matching.pair x p a
  constructor
  · intro h
    refine ⟨h _ _ ((Matching.partner_iff p a p.partner).mpr rfl),?_⟩
    rintro (i|i) (j|j) e
    · contradiction
    · contradiction
    · contradiction
    apply h (.inr (.inr (p.places (.inr i)))) (.inr (.inr (p.places (.inr j))))
    change b.blocks (.inr (p.places (.inr i))) = b.blocks (.inr (p.places (.inr j)))
    unfold b
    rw [Matching.blocks_insert, Matching.blocks_insert]
    exact congrArg Nat.succ (show a.blocks i = a.blocks j from e)
  · rintro ⟨eq,h⟩ (i|i) (j|j) e
    · contradiction
    · contradiction
    · contradiction
    change b.blocks i = b.blocks j at e
    change v i = v j
    have split (i : Places (x :: m)) :
        (v i = v (.inl ()) ∧ b.blocks i = 0) ∨
        ∃ r, v i = v (.inr (p.places (.inr r))) ∧ b.blocks i = Nat.succ (a.blocks r) := by
      change Unit ⊕ Places m at i
      rcases i with ⟨⟩|i
      · exact Or.inl ⟨rfl,rfl⟩
      obtain ⟨j,rfl⟩ := p.places.surjective i
      rcases j with ⟨⟩|j
      · exact Or.inl ⟨eq.symm, Matching.blocks_insert p a (.inl ())⟩
      · exact Or.inr ⟨j,rfl, Matching.blocks_insert p a (.inr j)⟩
    rcases split i with ⟨a₁,a₂⟩ | ⟨r,a₁,a₂⟩ <;>
      rcases split j with ⟨b₁,b₂⟩ | ⟨s,b₁,b₂⟩ <;> rw [a₂,b₂] at e
    · exact a₁.trans b₁.symm
    · contradiction
    · contradiction
    · exact a₁.trans ((h (.inr r) (.inr s) (Nat.succ.inj e)).trans b₁.symm)

variable {k : Type} [Field k] (t : k)

def Matching.rowMap (a : Matching d l) : empty t ⟶ placeRow t l :=
  PartitionDiagram.diagram (X := empty t) (Y := placeRow t l) a.pattern

theorem juxtapose_pair :
    (pointCup t ⊗ₘ a.rowMap t) ≫
      relabel (X := join (join (point t) (point t)) (placeRow t l))
        (Y := placeRow t (x :: m)) (attached p) =
      (λ_ (empty t)).hom ≫ (Matching.pair x p a).rowMap t := by
  rw [tensor_eq, pointCup, Matching.rowMap, Matching.rowMap, juxtapose_diagram, left_hom]
  apply diagram_natural
  intro n u v
  erw [matrix, matrix, respects_parallel, respects_cup, respects_pair]
  have left : (v ∘ attached p ∘ Sum.inl) ∘ Sum.inl = (v ∘ attached p ∘ Sum.inl) ∘ Sum.inr ↔
      v (.inl ()) = v (.inr p.partner) :=
    ⟨fun h => congrFun h (),fun h => funext fun ⟨⟩ => h⟩
  split <;> rename_i h <;> split <;> rename_i g
  · rfl
  · exact (g ⟨left.mp h.1,h.2⟩).elim
  · exact (h ⟨left.mpr g.1,g.2⟩).elim
  · rfl

end CatLib.OrientedBrauer
