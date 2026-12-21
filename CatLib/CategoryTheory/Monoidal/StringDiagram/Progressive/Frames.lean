/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:18:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Interchange

/-! # Single-box strips and insertions under a frame -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}

namespace Frame

def wrap (s : Diagram I a b) : (k : Frame I) → Diagram I (k.plug a) (k.plug b)
  | .hole => s
  | .left x k => .parallel (.identity x) (k.wrap s)
  | .right k x => .parallel (k.wrap s) (.identity x)

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  [MonoidalCategory D] (c : I → C) (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]
  (s : Diagram I a b)

def label : (k : Frame I) → s.Label c ≃ (k.wrap s).Label c
  | .hole => Equiv.refl _
  | .left _ k => (label k).trans (Equiv.punitProd _).symm
  | .right k _ => (label k).trans (Equiv.prodPUnit _).symm

theorem value (k : Frame I) (u : s.Label c) :
    (k.wrap s).value c (k.label c s u) = k.place c (s.value c u) := by
  induction k with
  | hole => rfl
  | left x k H =>
    change (𝟙 (x.obj c) ⊗ₘ (k.wrap s).value c (k.label c s u)) = _
    rw [H,id_tensorHom]; rfl
  | right k x H =>
    change ((k.wrap s).value c (k.label c s u) ⊗ₘ 𝟙 (x.obj c)) = _
    rw [H,tensorHom_id]; rfl

theorem transport (k : Frame I) (u : s.Label c) :
    (k.wrap s).transport c F (k.label c s u) = k.label _ s (s.transport c F u) := by
  induction k with
  | hole => rfl
  | left x k H => exact Prod.ext rfl H
  | right k x H => exact Prod.ext H rfl

def pre : Frame I → List I
  | .hole => []
  | .left x k => x.word ++ k.pre
  | .right k _ => k.pre

def suffix : Frame I → List I
  | .hole => []
  | .left _ k => k.suffix
  | .right k x => k.suffix ++ x.word

theorem word (k : Frame I) (x : Boundary I) :
    (k.plug x).word = k.pre ++ x.word ++ k.suffix := by
  induction k <;> simp_all [plug,pre,suffix,Boundary.word]

end Frame
namespace Block

theorem wrap (k : Frame I) (s : Diagram I a b) :
    mk (k.wrap s) = wires k.pre * mk s * wires k.suffix := by
  induction k <;> simp_all [Frame.wrap,Frame.pre,Frame.suffix,← mul_mk,id_word,
    wires_append,mul_assoc]

theorem after (k : Frame I) (s : Diagram I x (k.plug a)) (t : Diagram I a b) :
    mk (Diagram.after k s t) = (mk s ≫ᵇ wires k.pre * mk t * wires k.suffix) := by
  rw [← wrap,stack_mk]
  apply sound
  refine ⟨.refl _,.refl _,?_⟩
  intro C D _ _ _ _ c F _ _
  refine ⟨Equiv.prodCongr (Equiv.refl _) (k.label c t),fun u => ?_⟩
  change s.Label c × t.Label c at u
  rcases u with ⟨v,w⟩
  simp [Diagram.seq,Diagram.value,Diagram.transport,Move.iso,Frame.place]
  rw [← Frame.value c,← Frame.value (F.obj ∘ c),← Frame.transport]
  exact ⟨rfl,rfl⟩

theorem before (k : Frame I) (s : Diagram I a b) (t : Diagram I (k.plug b) x) :
    mk (Diagram.before k s t) = (wires k.pre * mk s * wires k.suffix ≫ᵇ mk t) := by
  rw [← wrap,stack_mk]
  apply sound
  refine ⟨.refl _,.refl _,?_⟩
  intro C D _ _ _ _ c F _ _
  refine ⟨Equiv.prodCongr (k.label c s) (Equiv.refl _),fun u => ?_⟩
  change s.Label c × t.Label c at u
  rcases u with ⟨v,w⟩
  simp [Diagram.seq,Diagram.value,Diagram.transport,Move.iso,Frame.place]
  rw [← Frame.value c,← Frame.value (F.obj ∘ c),← Frame.transport]
  exact ⟨rfl,rfl⟩

theorem forward (s : Diagram I a (x ⋆ᵇ y)) (t : Diagram I (y ⋆ᵇ z) b) :
    mk (s.forward t) = (mk s * wires z.word ≫ᵇ wires x.word * mk t) := by
  rw [← id_word,← id_word,mul_mk,mul_mk,stack_move _ _ (.assoc _ _ _)]
  apply sound
  refine ⟨.refl _,.refl _,?_⟩
  intro C D _ _ _ _ c F _ _
  refine ⟨Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.punitProd _).symm,fun u => ?_⟩
  simp [Diagram.seq,Diagram.value,Diagram.transport,Move.iso,Frame.place,obj]
  exact ⟨rfl,rfl⟩

theorem backward (s : Diagram I a (y ⋆ᵇ z)) (t : Diagram I (x ⋆ᵇ y) b) :
    mk (s.backward t) = (wires x.word * mk s ≫ᵇ mk t * wires z.word) := by
  rw [← id_word,← id_word,mul_mk,mul_mk,stack_move _ _ (.symm (.assoc _ _ _))]
  apply sound
  refine ⟨.refl _,.refl _,?_⟩
  intro C D _ _ _ _ c F _ _
  refine ⟨Equiv.prodCongr (Equiv.punitProd _).symm (Equiv.prodPUnit _).symm,fun u => ?_⟩
  simp [Diagram.seq,Diagram.value,Diagram.transport,Move.iso,Frame.place,obj]
  exact ⟨rfl,rfl⟩

end Block
end CatLib.StringDiagram
