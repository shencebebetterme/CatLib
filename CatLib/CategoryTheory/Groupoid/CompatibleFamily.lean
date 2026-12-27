/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:54:15 +08:00
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Skeletal

/-! # Equivariant choices on groupoids

A coherent family can be chosen along a groupoid when the condition
is compatible with composition, can be transported along isomorphisms,
and holds on loops for some initial choice at every object.
-/

@[expose] public section
namespace CategoryTheory.Groupoid
variable {C : Type*} [Category* C] [IsGroupoid C]

/-- Transport one choice in each component to obtain a simultaneous
choice compatible with all arrows. -/
theorem exists_compatible_family (P : C → Type*)
    (R : ∀ {X Y : C}, P X → P Y → (X ⟶ Y) → Prop)
    (comp : ∀ {X Y Z} {p : P X} {q : P Y} {r : P Z} {a b},
      R p q a → R q r b → R p r (a ≫ b))
    (transport : ∀ {X Y} (i : X ≅ Y) (q : P Y), ∃ p : P X,
      R p q i.hom ∧ R q p i.inv)
    (base : ∀ X, P X)
    (loops : ∀ X (a : X ⟶ X), R (base X) (base X) a) :
    ∃ p : ∀ X, P X, ∀ {X Y} (f : X ⟶ Y), R (p X) (p Y) f := by
  let S := skeletonEquivalence C
  let X₀ (X : C) := S.functor.obj (S.inverse.obj X)
  let i (X : C) : X ≅ X₀ X := (S.counitIso.app X).symm
  choose p hp using fun X => transport (i X) (base (X₀ X))
  have at_base {X Y} (e : X = Y) (a : X ⟶ Y) : R (base X) (base Y) a := by
    subst Y
    exact loops X a
  refine ⟨p, ?_⟩
  intro X Y f
  have h : X₀ X = X₀ Y :=
    congrArg S.functor.obj (skeleton_skeletal C ⟨S.inverse.mapIso (asIso f)⟩)
  have w := at_base h ((i X).inv ≫ f ≫ (i Y).hom)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    using comp (hp X).1 (comp w (hp Y).2)

end CategoryTheory.Groupoid
