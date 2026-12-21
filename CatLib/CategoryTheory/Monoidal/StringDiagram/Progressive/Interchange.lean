/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:17:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Vertical

/-! # Strict composition and interchange for progressive blocks -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
namespace Block
variable {a b x y z w : Boundary I}
variable {f g h i : Block I}

theorem present (p : f.src = a.word) (q : f.tgt = b.word) :
    ∃ s : Diagram I a b, f = mk s := by
  induction f using induction with
  | h s =>
    exact ⟨s.reframe (.ofWord p.symm) (.ofWord q),(reframe _ _ _).symm⟩

theorem stack_assoc (p : f.tgt = g.src) (q : g.tgt = h.src) :
    (f ≫ᵇ g) ≫ᵇ h = f ≫ᵇ g ≫ᵇ h := by
  induction f using induction with
  | @h a b s =>
    induction h using induction with
    | @h x y t =>
      obtain ⟨r,rfl⟩ := present (a := b) (b := x) p.symm q
      simp only [stack_mk]
      apply sound
      refine ⟨.refl _,.refl _,?_⟩
      intro C D _ _ _ _ c F _ _
      exact ⟨Equiv.prodAssoc _ _ _,fun u => by
        simp [Diagram.seq,Diagram.value,Diagram.transport,Frame.place,Move.iso]
        exact ⟨rfl,rfl⟩⟩

theorem interchange (p : f.tgt = g.src) (q : h.tgt = i.src) :
    (f * h ≫ᵇ g * i) = (f ≫ᵇ g) * (h ≫ᵇ i) := by
  induction f using induction with
  | @h a b s =>
    induction h using induction with
    | @h x y t =>
      obtain ⟨r,R⟩ := present (a := b) (b := flat g.tgt) p.symm (word_flat _).symm
      obtain ⟨v,V⟩ := present (a := y) (b := flat i.tgt) q.symm (word_flat _).symm
      rw [R,V]
      simp only [mul_mk,stack_mk]
      apply sound
      refine ⟨.refl _,.refl _,?_⟩
      intro C D _ _ _ _ c F _ _
      refine ⟨Equiv.prodProdProdComm _ _ _ _,fun u => ?_⟩
      simp [Diagram.seq,Diagram.value,Diagram.transport,Frame.place,Move.iso,
        tensorHom_comp_tensorHom]
      exact ⟨rfl,rfl⟩

theorem wires_stack {l : List I} (p : l = f.src) : wires l ≫ᵇ f = f := by
  subst l
  induction f using induction
  rw [mk_src,← id_word,stack_mk]
  apply sound
  refine ⟨.refl _,.refl _,?_⟩
  intro C D _ _ _ _ c F _ _
  exact ⟨Equiv.punitProd _,fun u => by
    simp [Diagram.seq,Diagram.value,Diagram.transport,Frame.place,Move.iso]
    exact ⟨rfl,rfl⟩⟩

theorem stack_wires {l : List I} (p : f.tgt = l) : f ≫ᵇ wires l = f := by
  subst l
  induction f using induction
  rw [mk_tgt,← id_word,stack_mk]
  apply sound
  refine ⟨.refl _,.refl _,?_⟩
  intro C D _ _ _ _ c F _ _
  exact ⟨Equiv.prodPUnit _,fun u => by
    simp [Diagram.seq,Diagram.value,Diagram.transport,Frame.place,Move.iso]
    exact ⟨comp_id _,comp_id _⟩⟩

@[simp] theorem wires_left (f : Block I) : wires f.src ≫ᵇ f = f := wires_stack rfl
@[simp] theorem wires_right (f : Block I) : f ≫ᵇ wires f.tgt = f := stack_wires rfl

theorem tensor (f g : Block I) :
    f * g = (f * wires g.src ≫ᵇ wires f.tgt * g) := by
  rw [interchange (by simp) (by simp),wires_left,wires_right]

end Block
end CatLib.StringDiagram
