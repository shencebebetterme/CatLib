/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:58:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairedMates

/-! # Transport to dual presentations by reversing the summand maps -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory MonoidalPreadditive FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C]
    {X Y A B : C} {d : FusionTree I × FusionTree I → ℕ} {l : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

structure Partner {C : Type*} [Category* C] [MonoidalCategory C]
    (L : I → C) (x : FusionTree I) where
  word : FusionTree I
  duality : ExactPairing (x.obj L) (word.obj L)

namespace SumFrame
variable (t : ∀ s, Partner L s) (x : SumFrame L X) (y : SumFrame L Y)
    (a : ExactPairing X A) (b : ExactPairing Y B)

def dual : SumFrame L A where
  size := x.size
  label i := (t (x.label i)).word
  ι i := Paired.mate a (t (x.label i)).duality (x.π i)
  π i := Paired.mate (t (x.label i)).duality a (x.ι i)
  diag i := by rw [Paired.comp, x.diag, Paired.id]
  off i j hne := by rw [Paired.comp, x.off j i hne.symm, Paired.zero]
  total := by
    simp only [Paired.comp]
    rw [Paired.sum, x.total, Paired.id]

theorem dual_entry (f : X ⟶ Y) (i : Fin y.size) (j : Fin x.size) :
    (dual t y b).entry (dual t x a) (Paired.mate a b f) i j =
      Paired.mate (t (x.label j)).duality (t (y.label i)).duality (x.entry y f j i) := by
  simp only [BlockFrame.entry, dual, Paired.comp, Category.assoc]

def Mates (l : Lattice k L d) (w : AbsoluteValue k ℝ≥0) : Prop :=
  ∀ (i j : FusionTree I) (f : i.obj L ⟶ j.obj L), l.sizes w i j f ≤ 1 →
    l.sizes w (t j).word (t i).word (Paired.mate (t i).duality (t j).duality f) ≤ 1

theorem dual_le (h : Mates t l w) {f : X ⟶ Y} (hf : norm x y l w f ≤ 1) :
    norm (dual t y b) (dual t x a) l w (Paired.mate a b f) ≤ 1 := by
  rw [norm_le_iff]
  intro i j
  rw [dual_entry]
  exact h _ _ _ ((entry_le x y l w f j i).trans hf)

end SumFrame

namespace SumFrame
variable {D : Type*} [Category* D] [MonoidalCategory D] [RightRigidCategory D]
    (F : D ⥤ C) [F.Monoidal] (t : ∀ s, Partner L s)

def dualImage (U : D) (x : SumFrame L (F.obj U)) : SumFrame L (F.obj (Uᘁ : D)) :=
  dual t x (Paired.push (HasRightDual.exact (X := U)) F)

theorem dualImage_le (h : Mates t l w) {U V : D}
    (x : SumFrame L (F.obj U)) (y : SumFrame L (F.obj V)) (f : U ⟶ V)
    (hf : norm x y l w (F.map f) ≤ 1) :
    norm (dualImage F t V y) (dualImage F t U x) l w (F.map (rightAdjointMate f)) ≤ 1 := by
  let a := HasRightDual.exact (X := U)
  let b := HasRightDual.exact (X := V)
  change norm _ _ _ _ (F.map (Paired.mate a b f)) ≤ _
  rw [Paired.map]
  exact dual_le t x y (Paired.push a F) (Paired.push b F) h hf

end SumFrame
end CatLib.Frobenius.FusionTree
