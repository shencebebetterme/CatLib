/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:59:33 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Differential

/-! # Transport of the augmented bar resolution

An isomorphism interchanging a functor and one bar factor determines
an isomorphism at all powers. Compatibility with the counit suffices
for compatibility with the differential.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {G : C ⥤ C} {F : D ⥤ D} {H : C ⥤ D} {ε : G ⟶ 𝟭 C} {σ : F ⟶ 𝟭 D}

/-- Interchange with a counit-preserving functor. -/
structure Interchange (ε : G ⟶ 𝟭 C) (σ : F ⟶ 𝟭 D) (H : C ⥤ D) where
  iso : H ⋙ F ≅ G ⋙ H
  counit : ∀ X, iso.hom.app X ≫ H.map (ε.app X) = σ.app (H.obj X)

namespace Interchange

variable (p : Interchange ε σ H)

/-- Move the functor through all the bar factors, starting at the argument. -/
def iterate : (n : ℕ) → (X : C) → term F n (H.obj X) ≅ H.obj (term G n X)
  | 0, _ => Iso.refl _
  | n+1, X => (power F n).mapIso (p.iso.app X) ≪≫ iterate n (G.obj X)

theorem iterate_succ (n : ℕ) (X : C) :
    (p.iterate (n+1) X).hom =
      (power F n).map (p.iso.hom.app X) ≫ (p.iterate n (G.obj X)).hom := rfl

@[reassoc] theorem naturality (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    (power F n).map (H.map f) ≫ (p.iterate n Y).hom =
      (p.iterate n X).hom ≫ H.map ((power G n).map f) := by
  induction n generalizing X Y with
  | zero => exact (comp_id _).trans (id_comp _).symm
  | succ n ih =>
    have e : F.map (H.map f) ≫ p.iso.hom.app Y = p.iso.hom.app X ≫ H.map (G.map f) :=
      p.iso.hom.naturality f
    rw [iterate_succ, iterate_succ, map_succ, ← assoc, ← CategoryTheory.Functor.map_comp,
      e, CategoryTheory.Functor.map_comp, assoc, ih, assoc]
    rfl

/-- The natural isomorphism on powers. -/
def powers (n : ℕ) : H ⋙ power F n ≅ power G n ⋙ H :=
  NatIso.ofComponents (p.iterate n) (fun f => p.naturality n f)

variable [Preadditive C] [Preadditive D] [H.Additive]

@[reassoc] theorem differential (n : ℕ) (X : C) :
    (p.iterate (n+1) X).hom ≫ H.map (d ε n X) =
      d σ n (H.obj X) ≫ (p.iterate n X).hom := by
  induction n generalizing X with
  | zero =>
    change (p.iso.hom.app X ≫ 𝟙 _) ≫ H.map (ε.app X) = σ.app (H.obj X) ≫ 𝟙 _
    rw [comp_id, comp_id, p.counit]
  | succ n ih =>
    rw [d_succ, H.map_sub, Preadditive.comp_sub, d_succ, Preadditive.sub_comp]
    apply congrArg₂ Sub.sub
    · rw [p.iterate_succ (n+1), assoc, ← p.naturality, ← assoc, ← CategoryTheory.Functor.map_comp,
        p.counit]
    · erw [p.iterate_succ (n+1), assoc, ih, ← assoc, natural, assoc, p.iterate_succ n]
      rfl

end Interchange

end CatLib.Bar
