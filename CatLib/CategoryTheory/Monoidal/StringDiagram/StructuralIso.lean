/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:27:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.PermutationCoherence
public import Mathlib.CategoryTheory.Pi.Basic

/-! # Structural natural isomorphisms between tensor words

The inputs may vary simultaneously and independently. Occurrences with
the same label use the same input functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory BraidedCategory Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type*} {C : Type*} [Category* C] [MonoidalCategory C]

namespace Boundary

/-- Apply a family of maps at all the letters of a tensor word. -/
def map {c d : I → C} (f : c ⟶ d) : (a : Boundary I) → a.obj c ⟶ a.obj d
  | .empty => 𝟙 _
  | .wire i => f i
  | .pair a b => map f a ⊗ₘ map f b

theorem map_id (c : I → C) (a : Boundary I) : a.map (𝟙 c) = 𝟙 (a.obj c) := by
  induction a with
  | empty | wire => rfl
  | pair a b ih jh => simp only [map, ih, jh, tensorHom_id, id_whiskerRight, obj]

theorem map_comp {c d e : I → C} (f : c ⟶ d) (g : d ⟶ e) (a : Boundary I) :
    a.map (f ≫ g) = a.map f ≫ a.map g := by
  induction a with
  | empty => exact (Category.id_comp _).symm
  | wire => rfl
  | pair a b ih jh => rw [map, ih, jh, map, map, tensorHom_comp_tensorHom]

variable (C) in
/-- A bracketed word as a functor of its variables. -/
def functor (a : Boundary I) : (I → C) ⥤ C where
  obj c := a.obj c
  map f := a.map f
  map_id c := a.map_id c
  map_comp f g := a.map_comp f g

end Boundary

namespace StructuralPath
variable {a b : Boundary I}

section
variable [BraidedCategory C]

/-- The components along any path are natural, including for noninvertible maps. -/
theorem iso_naturality {c d : I → C} (f : c ⟶ d) (p : StructuralPath I a b) :
    a.map f ≫ (p.iso d).hom = (p.iso c).hom ≫ b.map f := by
  induction p with
  | refl => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | assoc => exact associator_naturality _ _ _
  | swap => exact braiding_naturality _ _
  | left => simp only [map, obj, iso, id_tensorHom, leftUnitor_naturality]
  | symm p ih =>
    simp only [iso, Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, ih, Iso.inv_hom_id_assoc]
  | trans p q ih jh =>
    simp only [iso, Iso.trans_hom, ← Category.assoc, ih, Category.assoc _ (Boundary.map f _), jh]
  | pair p q ih jh =>
    simp only [iso, tensorIso_hom, map, tensorHom_comp_tensorHom, ih, jh]

variable (C) in
/-- A path of expanded instances as a natural isomorphism. -/
def naturalIso (p : StructuralPath I a b) : a.functor C ≅ b.functor C :=
  NatIso.ofComponents (fun c => p.iso c) fun f => p.iso_naturality f

end

variable (C) [SymmetricCategory C]

/-- Parallel paths for a fixed permutation give equal natural isomorphisms. -/
theorem naturalIso_eq_of_route (p q : StructuralPath I a b) (h : p.route = q.route) :
    p.naturalIso C = q.naturalIso C :=
  Iso.ext (NatTrans.ext (funext fun c => coherence_of_route c p q h))

/-- For a multilinear word, the two endpoints suffice. -/
theorem naturalIso_eq (p q : StructuralPath I a b) (h : a.word.Nodup) :
    p.naturalIso C = q.naturalIso C :=
  Iso.ext (NatTrans.ext (funext fun c => coherence c p q h))

end StructuralPath
end CatLib.StringDiagram
