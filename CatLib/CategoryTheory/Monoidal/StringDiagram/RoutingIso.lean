/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:32:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.RealizeRoute
public import CatLib.CategoryTheory.Monoidal.StringDiagram.DetectRoute
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.GroupTheory.Perm.Basic

/-! # The canonical isomorphism of a permutation of tensor factors

The output-to-input convention composes the bijections in reverse order.
The formulas for disjoint blocks and for the block transposition are those
of Mac Lane (1963), §6, allowing distinct labels and arbitrary brackets.
-/

@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory BraidedCategory Boundary StructuralPath
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {a b x y : Boundary I}

/-- A permutation between words respecting their labels. -/
structure Routing (a b : Boundary I) where
  perm : b.Port ≃ a.Port
  preserves (i : b.Port) : a.letter (perm i) = b.letter i

namespace Routing

@[ext] theorem ext {r s : Routing a b} (h : r.perm = s.perm) : r = s := by
  cases r
  cases s
  congr

/-- Identity wiring. -/
def refl (a : Boundary I) : Routing a a := ⟨.refl _, fun _ => rfl⟩

/-- Serial composition. -/
def trans (r : Routing a b) (s : Routing b x) : Routing a x :=
  ⟨s.perm.trans r.perm, fun i => (r.preserves _).trans (s.preserves i)⟩

/-- Juxtaposition. -/
def pair (r : Routing a b) (s : Routing x y) : Routing (a ⋆ᵇ x) (b ⋆ᵇ y) :=
  ⟨Equiv.sumCongr r.perm s.perm, by
    intro i
    change b.Port ⊕ y.Port at i
    cases i with
    | inl j => exact r.preserves j
    | inr j => exact s.preserves j⟩

/-- Block interchange. -/
def swap (a b : Boundary I) : Routing (a ⋆ᵇ b) (b ⋆ᵇ a) :=
  ⟨(StructuralPath.swap a b).route, (StructuralPath.swap a b).letter_route⟩

/-- Choose any decomposition into crossings and changes of bracketing. -/
def path (r : Routing a b) : StructuralPath I a b :=
  (exists_route r.perm r.preserves).choose

theorem route_path (r : Routing a b) : r.path.route = r.perm :=
  (exists_route r.perm r.preserves).choose_spec

variable (c : I → C)

/-- The canonical morphism of a routing in a symmetric monoidal category. -/
def iso (r : Routing a b) : a.obj c ≅ b.obj c := r.path.iso c

theorem iso_eq (r : Routing a b) (p : StructuralPath I a b) (h : p.route = r.perm) :
    r.iso c = p.iso c :=
  Iso.ext (coherence_of_route c _ p (r.route_path.trans h.symm))

theorem unique (r : Routing a b) :
    ∃! e : a.obj c ≅ b.obj c, ∃ p : StructuralPath I a b, p.route = r.perm ∧ p.iso c = e :=
  ⟨r.iso c, ⟨r.path, r.route_path, rfl⟩, fun _ ⟨p, hp, he⟩ => he.symm.trans (r.iso_eq c p hp).symm⟩

theorem iso_refl (a : Boundary I) : (refl a).iso c = Iso.refl _ :=
  iso_eq c _ (.refl a) rfl

theorem iso_trans (r : Routing a b) (s : Routing b x) :
    (r.trans s).iso c = r.iso c ≪≫ s.iso c :=
  iso_eq c _ (r.path.trans s.path) (by rw [route, r.route_path, s.route_path]; rfl)

theorem iso_pair (r : Routing a b) (s : Routing x y) :
    (r.pair s).iso c = r.iso c ⊗ᵢ s.iso c :=
  iso_eq c _ (r.path.pair s.path) (by rw [route, r.route_path, s.route_path]; rfl)

theorem iso_swap (a b : Boundary I) :
    (swap a b).iso c = β_ (a.obj c) (b.obj c) :=
  iso_eq c _ (.swap a b) rfl

/-- No claim of faithfulness for a fixed object. The transformations on
types, by contrast, always distinguish the permutations. -/
theorem injective_types (a b : Boundary I) :
    Function.Injective (fun r : Routing a b => r.path.naturalIso (Type 0)) := by
  intro r s h
  exact ext (r.route_path.symm.trans (((types_iff r.path s.path).mp h).trans s.route_path))

/-- For one generating object any permutation of its occurrences acts. -/
def action (X : C) (w : Boundary Unit) :
    Equiv.Perm w.Port →* Aut (w.obj (fun _ => X)) where
  toFun σ := Aut.of <| iso (fun _ => X) (a := w) (b := w) ⟨σ.symm, fun _ => Subsingleton.elim _ _⟩
  map_one' := Aut.ext (iso_refl _ _)
  map_mul' σ τ := Aut.ext <| iso_trans (fun _ => X)
    (a := w) (b := w) (x := w) ⟨τ.symm, fun _ => Subsingleton.elim _ _⟩
    ⟨σ.symm, fun _ => Subsingleton.elim _ _⟩

/-- In §6 the action on an individual object need not be an inclusion of
the symmetric group. On two copies of the tensor unit the transposition
already acts like the identity. -/
theorem unit_not_injective (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C] :
    ¬ Function.Injective (action (𝟙_ C) (.wire () ⋆ᵇ .wire ())) := by
  let a : Boundary Unit := .wire ()
  let w := a ⋆ᵇ a
  let σ : Equiv.Perm w.Port := (swap a a).perm.symm
  have h : action (𝟙_ C) w σ = action (𝟙_ C) w 1 := by
    rw [map_one]
    apply Aut.ext
    change (swap a a).iso (fun _ => 𝟙_ C) = Iso.refl _
    rw [iso_swap]
    apply Iso.ext
    change (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _
    apply (cancel_mono (λ_ (𝟙_ C)).hom).mp
    rw [braiding_leftUnitor, Category.id_comp, unitors_equal]
  intro inj
  have e := DFunLike.congr_fun (inj h) (Sum.inl () : w.Port)
  change (Sum.inr () : Unit ⊕ Unit) = Sum.inl () at e
  cases e

end Routing
end CatLib.StringDiagram
