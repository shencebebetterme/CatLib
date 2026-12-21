/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:19:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Progressive.Frames

/-! # Every progressive diagram admits a sweep by single-box strips -/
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

section
variable (P : Block I → Prop)

/-- Sweep the boxes of a block with arbitrary untouched wires to either side. -/
def Advance (f : Block I) :=
  ∀ (d : Block I) (l r : List I), d.tgt = l ++ f.src ++ r →
    P d → P (d ≫ᵇ wires l * f * wires r)

theorem Advance.id (l : List I) : Advance P (wires l) := by
  intro d x y t h
  rwa [← wires_append,← wires_append,stack_wires (by simpa using t)]

variable {P}

theorem Advance.stack (a : Advance P f) (b : Advance P g) (q : f.tgt = g.src) :
    Advance P (f ≫ᵇ g) := by
  intro d l r t h
  rw [src_stack q] at t
  have k := a d l r t h
  have e : d.tgt = (wires l * f * wires r).src := by simp [t]
  have v := b _ l r (by rw [tgt_stack e]; simp [q]) k
  rwa [stack_assoc e (by simp [q]),interchange (by simp [q]) (by simp),
    interchange (by simp) q,wires_right' l,wires_right' r] at v
where
  wires_right' (s : List I) : (wires s ≫ᵇ wires s) = wires s := stack_wires (tgt_wires _)

theorem Advance.mul (a : Advance P f) (b : Advance P g) : Advance P (f*g) := by
  intro d l r t h
  rw [src_mul] at t
  have k := a d l (g.src ++ r) (by simpa using t) h
  have e : d.tgt = (wires l * f * wires (g.src ++ r)).src := by simp [t]
  have v := b _ (l ++ f.tgt) r (by rw [tgt_stack e]; simp) k
  rw [stack_assoc e (by simp)] at v
  rw [wires_append,wires_append,← mul_assoc (wires l * f),mul_assoc (wires l) f,
    mul_assoc (wires l) (wires f.tgt),interchange (by simp) (by simp),
    interchange (by simp) (by simp),wires_stack (p := (src_wires l).symm),
    wires_stack (p := (src_wires r).symm),← tensor] at v
  exact v

theorem Advance.all
    (step : ∀ x y : Boundary I, Advance P (mk (.box x y))) (f : Block I) : Advance P f := by
  induction f using induction with
  | h s =>
    induction s with
    | box => apply step
    | identity => rw [id_word]; apply Advance.id
    | reframe _ _ _ ih => rwa [reframe]
    | parallel _ _ ih ik => exact ih.mul ik
    | after k _ _ ih ik =>
      rw [after]
      exact ih.stack (((Advance.id _ _).mul ik).mul (Advance.id _ _)) (by simp [Frame.word])
    | before k _ _ ih ik =>
      rw [before]
      exact (((Advance.id _ _).mul ih).mul (Advance.id _ _)).stack ik (by simp [Frame.word])
    | forward _ _ ih ik =>
      rw [forward]
      exact (ih.mul (Advance.id _ _)).stack ((Advance.id _ _).mul ik) (by simp [word])
    | backward _ _ ih ik =>
      rw [backward]
      exact ((Advance.id _ _).mul ih).stack (ik.mul (Advance.id _ _)) (by simp [word])

theorem sweep (init : ∀ l, P (wires l))
    (step : ∀ x y : Boundary I, Advance P (mk (.box x y))) (f : Block I) : P f := by
  simpa using Advance.all step f (wires f.src) [] [] (by simp) (init _)

end

end Block
end CatLib.StringDiagram
