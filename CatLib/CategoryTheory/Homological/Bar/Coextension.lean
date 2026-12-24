/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:19:15 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Resolution

/-! # Comultiplication and coextension of a bar cochain

Insert the comultiplication between two words of lengths `m` and
`n`. No cocycle condition is needed for this construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (G : Comonad C)
local notation "P" => power (Comonad.toFunctor G)
local notation "T" => term (Comonad.toFunctor G)
variable {X X' Y Y' Z : C}

/-- Extend an arrow out of `GX` to an arrow of cofree coalgebras. -/
def coextend (g : G.obj X ⟶ Y) : G.obj X ⟶ G.obj Y :=
  G.δ.app X ≫ G.map g

@[reassoc (attr := simp)]
theorem coextend_counit (g : G.obj X ⟶ Y) :
    coextend G g ≫ G.ε.app Y = g := by
  rw [coextend, assoc, G.counit_naturality, G.left_counit_assoc]

theorem coextend_map (a : X' ⟶ X) (g : G.obj X ⟶ Y) :
    G.map a ≫ coextend G g = coextend G (G.map a ≫ g) := by
  rw [coextend, coextend, G.delta_naturality_assoc, CategoryTheory.Functor.map_comp]

theorem coextend_comp (g : G.obj X ⟶ Y) (f : G.obj Y ⟶ Z) :
    coextend G (coextend G g ≫ f) = coextend G g ≫ coextend G f := by
  simp only [coextend, CategoryTheory.Functor.map_comp, assoc, G.delta_naturality_assoc,
    G.coassoc_assoc]

/-- Unsigned lift from degree `m` to the term indexed by `n`.
We use `n + m` so the recursion strips the inner variables first. -/
def extendAt (n : ℕ) : (m : ℕ) → {X Y : C} → (T (m+1) X ⟶ Y) →
    (T (n+m+1) X ⟶ T (n+1) Y)
  | 0, _, _, g => (P n).map (coextend G g)
  | m+1, X, _, g => extendAt n m (X := G.obj X) g

variable (n m : ℕ)

theorem extendAt_zero (g : G.obj X ⟶ Y) :
    extendAt G n 0 g = (P n).map (coextend G g) := rfl

theorem extendAt_succ (g : T (m+2) X ⟶ Y) :
    extendAt G n (m+1) g = extendAt G n m (X := G.obj X) g := rfl

theorem extendAt_counit (g : T (m+1) X ⟶ Y) :
    extendAt G 0 m g ≫ G.ε.app Y =
      eqToHom (congrArg (fun i => T (i+1) X) (Nat.zero_add m)) ≫ g := by
  induction m generalizing X with
  | zero =>
    simp only [eqToHom_refl, id_comp]
    exact coextend_counit G g
  | succ m ih => exact ih (X := G.obj X) g

theorem extendAt_map (a : X' ⟶ X) (g : T (m+1) X ⟶ Y) :
    (P (n+m+1)).map a ≫ extendAt G n m g =
      extendAt G n m ((P (m+1)).map a ≫ g) := by
  induction m generalizing X X' with
  | zero =>
    change (P n).map (G.map a) ≫ (P n).map (coextend G g) =
      (P n).map (coextend G (G.map a ≫ g))
    rw [← CategoryTheory.Functor.map_comp, coextend_map]
  | succ m ih => exact ih (G.map a) g

end CatLib.Bar
