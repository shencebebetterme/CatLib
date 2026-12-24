/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:58:21 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.RemainingVariables
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Free
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Expanding one coend variable of a Davydov–Yetter cochain
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

variable (p : HopfDouble.Relative F) {P Q : D} {n : ℕ}

/-- Keep the empty tensor slot at the left of each output word. -/
def moveUnit (F : C ⥤ D) : F ⋙ tensorRight (𝟙_ D) ≅ F ⋙ tensorLeft (𝟙_ D) :=
  NatIso.ofComponents (fun X => (ρ_ (F.obj X)) ≪≫ (λ_ (F.obj X)).symm) (by
    intro X Y f
    change F.map f ▷ 𝟙_ D ≫ (ρ_ _).hom ≫ (λ_ _).inv =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (𝟙_ D) ◁ F.map f
    rw [rightUnitor_naturality_assoc, leftUnitor_inv_naturality, assoc])

/-- Add the first variable by the universal family. -/
def expandOne (P : D) (t : Family F n (p P).obj (𝟙_ D) Q) : Family F (n+1) P (𝟙_ D) Q :=
  fun w => spread (p P) (moveUnit F) t w.1 w.2

theorem expandOne_head (t : Family F n (p P).obj (𝟙_ D) Q) (X : C) :
    atHead (expandOne p P t) X = prepend (F.obj X) ((p P).part.app X)
      ((ρ_ (F.obj X)).hom ≫ (λ_ (F.obj X)).inv) t := rfl

variable [RightRigidCategory D]

theorem expandOne_injective (P : D) :
    Function.Injective (expandOne p P (n := n) (Q := Q)) := by
  intro s t e
  apply spread_injective (p P) (moveUnit F)
  funext i
  exact congrArg (fun t => atHead t i) e

theorem expandOne_natural_iff (P : D) (t : Family F n (p P).obj (𝟙_ D) Q) :
    Natural (expandOne p P t) ↔ Natural t := by
  constructor
  · intro h
    exact (spread_natural_iff (p P) (moveUnit F) t).mp h.1
  · intro h
    exact ⟨(spread_natural_iff (p P) (moveUnit F) t).mpr h, spread_indexed (p P) (moveUnit F) t⟩

theorem expandOne_surjective {t : Family F (n+1) P (𝟙_ D) Q} (h : Natural t) :
    ∃ s : Family F n (p P).obj (𝟙_ D) Q, Natural s ∧ expandOne p P s = t := by
  obtain ⟨s, e⟩ := spread_surjective (p P) (moveUnit F) (t := fun i => atHead t i) h.2
  have ht : expandOne p P s = t := funext fun w => congrFun (congrFun e w.1) w.2
  exact ⟨s, (expandOne_natural_iff p P s).mp (ht.symm ▸ h), ht⟩

end CatLib.DavydovYetter.Bar
