/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:15:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Block

/-! # Horizontal juxtaposition and strips of identity wires -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
namespace Block
variable {a b x y z w : Boundary I}

theorem sound {s : Diagram I a b} {t : Diagram I x y}
    (h : Raw.Same ⟨_,_,s⟩ ⟨_,_,t⟩) : mk s = mk t := Quotient.sound h

theorem exact_mk {s : Diagram I a b} {t : Diagram I x y}
    (h : mk s = mk t) : Raw.Same ⟨_,_,s⟩ ⟨_,_,t⟩ := Quotient.exact h

@[simp] theorem reframe (p : Move I x a) (q : Move I b y) (s : Diagram I a b) :
    mk (s.reframe p q) = mk s := by
  apply sound
  refine ⟨p,q.symm,?_⟩
  intro C D _ _ _ _ c F _ _
  exact ⟨Equiv.refl _,fun u => by simp [Diagram.value,Diagram.transport,Move.iso]; exact ⟨rfl,rfl⟩⟩

def wires (s : List I) := mk (Diagram.identity (flat s))

@[simp] theorem src_wires (s : List I) : (wires s).src = s := word_flat _
@[simp] theorem tgt_wires (s : List I) : (wires s).tgt = s := word_flat _

theorem id_word (x : Boundary I) : mk (.identity x) = wires x.word := by
  apply sound
  refine ⟨.flatten _,.flatten _,?_⟩
  intro C D _ _ _ _ c F _ _
  exact ⟨Equiv.refl _,fun u => by simp [Diagram.value]⟩

theorem wires_append (s t : List I) : wires (s ++ t) = wires s * wires t := by
  symm
  apply sound
  have h : (flat s ⋆ᵇ flat t).word = (flat (s ++ t)).word := by simp [word]
  refine ⟨.ofWord h,.ofWord h,?_⟩
  intro C D _ _ _ _ c F _ _
  exact ⟨(Equiv.punitProd _),fun u => by simp [Diagram.value,obj]⟩

instance : One (Block I) := ⟨wires []⟩

@[simp] theorem wires_nil : wires ([] : List I) = 1 := rfl
@[simp] theorem src_one : (1 : Block I).src = [] := rfl
@[simp] theorem tgt_one : (1 : Block I).tgt = [] := rfl

instance : Monoid (Block I) where
  one_mul f := by
    induction f using induction with
    | @h a b s =>
      change mk ((Diagram.identity .empty).parallel s) = mk s
      apply sound
      refine ⟨.left a,.left b,?_⟩
      intro C D _ _ _ _ c F _ _
      exact ⟨Equiv.punitProd _,fun u => by
        simp [Diagram.value,Diagram.transport,Move.iso,obj]; exact ⟨rfl,rfl⟩⟩
  mul_one f := by
    induction f using induction with
    | @h a b s =>
      change mk (s.parallel (Diagram.identity .empty)) = mk s
      apply sound
      refine ⟨.right a,.right b,?_⟩
      intro C D _ _ _ _ c F _ _
      exact ⟨Equiv.prodPUnit _,fun u => by
        simp [Diagram.value,Diagram.transport,Move.iso,obj]; exact ⟨rfl,rfl⟩⟩
  mul_assoc f g h := by
    induction f using induction; induction g using induction; induction h using induction
    apply sound
    refine ⟨.assoc _ _ _,.assoc _ _ _,?_⟩
    intro C D _ _ _ _ c F _ _
    exact ⟨Equiv.prodAssoc _ _ _,fun u => by
      simp only [Raw.pair,Diagram.value,Diagram.transport,Move.iso,obj]
      exact ⟨associator_naturality _ _ _,associator_naturality _ _ _⟩⟩

end Block
end CatLib.StringDiagram
