/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:28:08 +08:00
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-! # Equivalences with prescribed object preimages

Keeping the chosen representative G(Y) and comparison F(G(Y)) ≅ Y
definitionally visible makes it possible to compute with a transported tensor product.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Functor
universe v w u t
variable {C : Type u} {D : Type t} [Category.{v} C] [Category.{w} D]
  (F : C ⥤ D) [F.Full] [F.Faithful] (G : D → C) (ε : ∀ Y, F.obj (G Y) ≅ Y)

/-- Extend a choice of preimages to morphisms by lifting ε_X ≫ f ≫ ε_Y⁻¹. -/
def inverseWithPreimages : D ⥤ C where
  obj := G
  map {X Y} f := F.preimage ((ε X).hom ≫ f ≫ (ε Y).inv)
  map_id X := by apply F.map_injective; simp
  map_comp f g := by apply F.map_injective; simp

/-- A fully faithful functor with chosen preimages is an equivalence with counit ε. -/
def equivalenceWithPreimages : C ≌ D where
  functor := F
  inverse := F.inverseWithPreimages G ε
  unitIso := NatIso.ofComponents (fun X => (F.preimageIso (ε (F.obj X))).symm)
    (fun f => F.map_injective (by simp [inverseWithPreimages]))
  counitIso := NatIso.ofComponents ε (by simp [inverseWithPreimages])
  functor_unitIso_comp X := by
    change F.map (F.preimage (ε (F.obj X)).inv) ≫ (ε (F.obj X)).hom = _
    simp

end CategoryTheory.Functor
