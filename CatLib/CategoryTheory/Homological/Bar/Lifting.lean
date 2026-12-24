/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:21:37 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Resolution

/-! # The comparison diagram for the relative Yoneda product

The component in degree `n` of a lift of an `m`-cocycle maps
`Pₘ₊ₙ` to `Qₙ`. We keep the augmentation objects in slot zero,
as in the definition of `Augmented`. See FGS (19).
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] (P Q : Augmented C)

/-- Reindex an unaugmented resolution term. -/
def castTerm {i j : ℕ} (h : i = j) : P.obj (i+1) ⟶ P.obj (j+1) :=
  eqToHom (congrArg (fun l => P.obj (l+1)) h)

@[reassoc (attr := simp)]
theorem castTerm_trans {i j l : ℕ} (h : i = j) (e : j = l) :
    P.castTerm h ≫ P.castTerm e = P.castTerm (h.trans e) := by
  subst i j
  exact id_comp _

@[reassoc]
theorem d_castTerm {i j : ℕ} (h : i = j) :
    P.d (i+1) ≫ P.castTerm h =
      P.castTerm (congrArg (· + 1) h) ≫ P.d (j+1) := by
  subst i
  exact (comp_id _).trans (id_comp _).symm

/-- The dotted arrows of the Yoneda comparison diagram. -/
structure Lifting (m : ℕ) (g : P.obj (m+1) ⟶ Q.obj 0) where
  map (n : ℕ) : P.obj (m+n+1) ⟶ Q.obj (n+1)
  start : map 0 ≫ Q.d 0 = g
  step (n : ℕ) : P.d (m+n+1) ≫ map n = map (n+1) ≫ Q.d (n+1)

variable {P Q} {m : ℕ} {g : P.obj (m+1) ⟶ Q.obj 0}

namespace Lifting

variable (l : P.Lifting Q m g) {Y : C}

/-- Compose with the indicated arrow in the diagram. -/
def compose (n : ℕ) (f : Q.obj (n+1) ⟶ Y) : P.obj (m+n+1) ⟶ Y :=
  l.map n ≫ f

theorem closed (n : ℕ) {f : Q.obj (n+1) ⟶ Y} (hf : Q.d (n+1) ≫ f = 0) :
    P.d (m+n+1) ≫ l.compose n f = 0 := by
  rw [compose, ← assoc, l.step, assoc, hf, comp_zero]

end Lifting
end CatLib.Augmented
