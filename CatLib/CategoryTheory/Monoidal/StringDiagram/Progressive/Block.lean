/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:14:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Coherence

/-! # Blocks of a progressive diagram, independent of framing

Equivalence carries labels bijectively and respects both evaluations.
It imposes no Frobenius law on the functor used to transport the labels.
-/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}

structure Raw (I : Type u) where
  src : Boundary I
  tgt : Boundary I
  term : Diagram I src tgt

namespace Raw

def Same (f g : Raw I) :=
  ∃ (p : Move I f.src g.src) (q : Move I f.tgt g.tgt),
    ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D] [MonoidalCategory C]
      [MonoidalCategory D] (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal],
    ∃ e : f.term.Label c ≃ g.term.Label c, ∀ u,
      f.term.value c u ≫ (q.iso c).hom = (p.iso c).hom ≫ g.term.value c (e u) ∧
      f.term.value (F.obj ∘ c) (f.term.transport c F u) ≫ (q.iso (F.obj ∘ c)).hom =
        (p.iso (F.obj ∘ c)).hom ≫ g.term.value (F.obj ∘ c) (g.term.transport c F (e u))

variable {f g h : Raw I}

theorem Same.refl (f : Raw I) : Same f f := by
  refine ⟨.refl _,.refl _,?_⟩
  intro C D _ _ _ _ c F _ _
  exact ⟨Equiv.refl _,fun u => by simp [Move.iso]⟩

theorem Same.symm (t : Same f g) : Same g f := by
  obtain ⟨p,q,k⟩ := t
  refine ⟨p.symm,q.symm,?_⟩
  intro C D _ _ _ _ c F _ _
  obtain ⟨e,H⟩ := k c F
  refine ⟨e.symm,fun u => ?_⟩
  obtain ⟨a,b⟩ := H (e.symm u)
  simp only [Equiv.apply_symm_apply] at a b
  simp only [Move.iso,Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,← a,← b]
  simp

theorem Same.trans (t : Same f g) (r : Same g h) : Same f h := by
  obtain ⟨p,q,k⟩ := t
  obtain ⟨p',q',k'⟩ := r
  refine ⟨p.trans p',q.trans q',?_⟩
  intro C D _ _ _ _ c F _ _
  obtain ⟨e,H⟩ := k c F
  obtain ⟨e',H'⟩ := k' c F
  refine ⟨e.trans e',fun u => ?_⟩
  obtain ⟨a,b⟩ := H u
  obtain ⟨d,r⟩ := H' (e u)
  simp only [Move.iso,Iso.trans_hom,Equiv.trans_apply]
  constructor
  · rw [← Category.assoc,a,Category.assoc,d,Category.assoc]
  · rw [← Category.assoc,b,Category.assoc,r,Category.assoc]

instance : Setoid (Raw I) where
  r := Same
  iseqv := ⟨Same.refl, Same.symm, Same.trans⟩

theorem Same.src (t : Same f g) : f.src.word = g.src.word := t.choose.word
theorem Same.tgt (t : Same f g) : f.tgt.word = g.tgt.word := t.choose_spec.choose.word

def pair (f g : Raw I) : Raw I := ⟨_,_,.parallel f.term g.term⟩

theorem Same.pair {i : Raw I} (t : Same f g) (r : Same h i) : Same (f.pair h) (g.pair i) := by
  obtain ⟨p,q,k⟩ := t
  obtain ⟨p',q',k'⟩ := r
  refine ⟨p.pair p',q.pair q',?_⟩
  intro C D _ _ _ _ c F _ _
  obtain ⟨e,H⟩ := k c F
  obtain ⟨e',H'⟩ := k' c F
  refine ⟨Equiv.prodCongr e e',fun u => ?_⟩
  obtain ⟨a,b⟩ := H u.1
  obtain ⟨d,r⟩ := H' u.2
  simp only [Raw.pair,Move.iso,tensorIso_hom,Diagram.value,Diagram.transport,
    tensorHom_comp_tensorHom,a,b,d,r]
  exact ⟨rfl,rfl⟩

end Raw

def Block (I : Type u) := Quotient (inferInstance : Setoid (Raw I))

namespace Block
variable {a b x y z w : Boundary I}

def mk (f : Diagram I a b) : Block I := Quotient.mk' (Raw.mk _ _ f)

def src : Block I → List I :=
  Quotient.lift (fun f : Raw I => f.src.word) fun _ _ h => Raw.Same.src h

def tgt : Block I → List I :=
  Quotient.lift (fun f : Raw I => f.tgt.word) fun _ _ h => Raw.Same.tgt h

instance : Mul (Block I) := ⟨Quotient.lift₂ (fun f g => Quotient.mk' (Raw.pair f g))
  fun _ _ _ _ h t => Quotient.sound (Raw.Same.pair h t)⟩

@[simp] theorem mk_src (f : Diagram I a b) : (mk f).src = a.word := rfl
@[simp] theorem mk_tgt (f : Diagram I a b) : (mk f).tgt = b.word := rfl

theorem mul_mk (f : Diagram I a b) (g : Diagram I x y) :
    mk f * mk g = mk (f.parallel g) := rfl

@[elab_as_elim] theorem induction {motive : Block I → Prop}
    (f : Block I) (h : ∀ {a b} (s : Diagram I a b), motive (mk s)) : motive f :=
  Quotient.inductionOn f fun s => h s.term

@[simp] theorem src_mul (f g : Block I) : (f*g).src = f.src ++ g.src := by
  induction f using induction; induction g using induction; rfl

@[simp] theorem tgt_mul (f g : Block I) : (f*g).tgt = f.tgt ++ g.tgt := by
  induction f using induction; induction g using induction; rfl

end Block
end CatLib.StringDiagram
