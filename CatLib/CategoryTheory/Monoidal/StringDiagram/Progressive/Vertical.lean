/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:16:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Horizontal

/-! # Progressive composition along any framing of the same wires -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}

namespace Raw
variable {f g h i : Raw I}

def glue (f g : Raw I) (p : Move I f.tgt g.src) : Raw I :=
  ⟨_,_,(Diagram.reframe (.refl _) p f.term).seq g.term⟩

theorem square {C : Type*} [Category* C] [MonoidalCategory C] (c : I → C)
    {p : Move I f.src h.src} {q : Move I f.tgt h.tgt}
    {r : Move I g.src i.src} {s : Move I g.tgt i.tgt}
    (m : Move I f.tgt g.src) (n : Move I h.tgt i.src)
    {a : f.src.obj c ⟶ f.tgt.obj c} {b : g.src.obj c ⟶ g.tgt.obj c}
    {d : h.src.obj c ⟶ h.tgt.obj c} {e : i.src.obj c ⟶ i.tgt.obj c}
    (H : a ≫ (q.iso c).hom = (p.iso c).hom ≫ d)
    (K : b ≫ (s.iso c).hom = (r.iso c).hom ≫ e) :
    a ≫ (m.iso c).hom ≫ b ≫ (s.iso c).hom =
      (p.iso c).hom ≫ d ≫ (n.iso c).hom ≫ e := by
  have z := Move.unique c (m.trans r) (q.trans n)
  simp only [Move.iso,Iso.trans_hom] at z
  rw [K,← Category.assoc (m.iso c).hom,z,Category.assoc,← Category.assoc,H,Category.assoc]

theorem Same.glue (t : Same f h) (u : Same g i)
    (m : Move I f.tgt g.src) (n : Move I h.tgt i.src) :
    Same (f.glue g m) (h.glue i n) := by
  obtain ⟨p,q,H⟩ := t
  obtain ⟨r,s,K⟩ := u
  refine ⟨p,s,?_⟩
  intro C D _ _ _ _ c F _ _
  obtain ⟨e,E⟩ := H c F
  obtain ⟨d,T⟩ := K c F
  refine ⟨Equiv.prodCongr e d,fun v => ?_⟩
  simp only [Raw.glue,Diagram.seq,Diagram.value,Diagram.transport,Frame.place,Move.iso,
    Iso.refl_hom,id_comp,Category.assoc]
  exact ⟨square c m n (E v.1).1 (T v.2).1,square _ m n (E v.1).2 (T v.2).2⟩

open Classical in
def stack (f g : Raw I) : Raw I :=
  if t : f.tgt.word = g.src.word then f.glue g (.ofWord t) else f

theorem Same.stack (t : Same f h) (u : Same g i) :
    Same (f.stack g) (h.stack i) := by
  unfold Raw.stack
  split <;> split
  · exact t.glue u _ _
  · have := t.tgt; have := u.src; grind
  · have := t.tgt; have := u.src; grind
  · exact t

end Raw
namespace Block

/-- Only used on matching boundaries. -/
def stack : Block I → Block I → Block I :=
  Quotient.lift₂ (fun f g => Quotient.mk' (Raw.stack f g))
    fun _ _ _ _ h t => Quotient.sound (Raw.Same.stack h t)

scoped infixr:55 " ≫ᵇ " => CatLib.StringDiagram.Block.stack

theorem stack_move (s : Diagram I a b) (t : Diagram I x y) (p : Move I b x) :
    mk s ≫ᵇ mk t = mk ((s.reframe (.refl _) p).seq t) := by
  apply Quotient.sound
  change Raw.Same (Raw.stack ⟨a,b,s⟩ ⟨x,y,t⟩) (Raw.glue ⟨a,b,s⟩ ⟨x,y,t⟩ p)
  rw [Raw.stack,dite_eq_left p.word]
  exact (Raw.Same.refl _).glue (.refl _) _ _

theorem stack_mk (s : Diagram I a b) (t : Diagram I b x) :
    mk s ≫ᵇ mk t = mk (s.seq t) := by
  rw [stack_move s t (.refl _)]
  apply sound
  refine ⟨.refl _,.refl _,?_⟩
  intro C D _ _ _ _ c F _ _
  exact ⟨Equiv.refl _,fun u => by
    simp [Diagram.seq,Diagram.value,Diagram.transport,Frame.place,Move.iso]
    exact ⟨rfl,rfl⟩⟩

variable {f g h i : Block I}

@[simp] theorem src_stack (t : f.tgt = g.src) : (f ≫ᵇ g).src = f.src := by
  induction f using induction; induction g using induction
  rw [stack_move _ _ (.ofWord t)]; rfl

@[simp] theorem tgt_stack (t : f.tgt = g.src) : (f ≫ᵇ g).tgt = g.tgt := by
  induction f using induction; induction g using induction
  rw [stack_move _ _ (.ofWord t)]; rfl

end Block
end CatLib.StringDiagram
