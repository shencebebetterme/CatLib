/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:51:19 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Center.Monoidal

/-! # The Drinfeld center of an ordered Morita corner

The monoidal category `EndMonoidal S` consists of endobimodules with
relative tensor product. A half-braiding is equivalent to commuting
with each endobimodule, since isomorphic elements of a partial order
are equal and the homs are subsingletons. The resulting equivalence
with central elements is braided and respects the underlying corner
objects. Combining with the regular translation equivalence realizes
the description by two-sided equivariant endomorphisms (EGNO §7.13).
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}

open MonoidalCategory

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [Quiver.IsThin C]

/-- In a thin monoidal category there is at most one half-braiding
on any given object. -/
theorem halfBraiding_unique {x : C} (a b : HalfBraiding x) : a = b := by
  obtain ⟨f, _, _⟩ := a
  obtain ⟨g, _, _⟩ := b
  have h : f = g := by funext y; exact Iso.ext (Subsingleton.elim _ _)
  cases h
  rfl

/-- For a thin monoidal category equality on underlying objects
detects equality in the Drinfeld center. -/
theorem center_ext {X Y : Center C} (h : X.1 = Y.1) : X = Y := by
  obtain ⟨x, a⟩ := X
  obtain ⟨y, b⟩ := Y
  change x = y at h
  subst y
  rw [halfBraiding_unique a b]

/-- The Drinfeld center of a thin category is thin. -/
theorem center_thin : Quiver.IsThin (Center C) :=
  fun _ _ => ⟨fun f g => Center.ext f g (Subsingleton.elim _ _)⟩

end

local instance endThin (S : Alg P) : Quiver.IsThin (EndMonoidal S) :=
  fun _ _ => inferInstanceAs (Subsingleton (_ ⟶ _))

local instance drinfeldThin (S : Alg P) : Quiver.IsThin (Center (EndMonoidal S)) :=
  center_thin

/-- The half-braiding witnesses the commutation equations by antisymmetry. -/
def centralElement (X : Center (EndMonoidal S)) : S.cornerCenter :=
  ⟨X.1, fun x => (X.2.β x).to_eq⟩

/-- Conversely a central element defines the half-braiding
`z ⊗ x ≅ x ⊗ z` by its commutation equation. -/
def halfBraided (z : S.cornerCenter) : Center (EndMonoidal S) :=
  ⟨z.val, {
    β := fun x => eqToIso (z.property x)
    monoidal := fun _ _ => Subsingleton.elim _ _
    naturality := fun _ => Subsingleton.elim _ _ }⟩

@[simp] theorem centralElement_halfBraided (z : S.cornerCenter) :
    centralElement (halfBraided z) = z := rfl

@[simp] theorem halfBraided_centralElement (X : Center (EndMonoidal S)) :
    halfBraided (centralElement X) = X := center_ext rfl

/-- Passing to the central element retains each inequality. -/
def fromDrinfeld (S : Alg P) : Center (EndMonoidal S) ⥤ S.cornerCenter where
  obj := centralElement
  map f := homOfLE (leOfHom f.f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Every inequality between central elements is compatible with the
half-braidings. -/
def toDrinfeld (S : Alg P) : S.cornerCenter ⥤ Center (EndMonoidal S) where
  obj := halfBraided
  map f := ⟨homOfLE (leOfHom f), fun _ => Subsingleton.elim _ _⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The ordered corner center realizes the Drinfeld center. -/
def drinfeldEquivalence (S : Alg P) : Center (EndMonoidal S) ≌ S.cornerCenter :=
  CategoryTheory.Equivalence.mk (fromDrinfeld S) (toDrinfeld S)
    (NatIso.ofComponents (fun X => eqToIso (halfBraided_centralElement X).symm)
      (fun _ => Subsingleton.elim _ _))
    (NatIso.ofComponents (fun z => eqToIso (centralElement_halfBraided z))
      (fun _ => Subsingleton.elim _ _))

instance drinfeldEquivalence_braided (S : Alg P) :
    (drinfeldEquivalence S).functor.Braided :=
  braidedOfThin _ rfl (fun _ _ => rfl)

instance drinfeldEquivalence_inverse_braided (S : Alg P) :
    (drinfeldEquivalence S).inverse.Braided :=
  braidedOfThin _ (center_ext rfl) (fun _ _ => center_ext rfl)

/-- The Drinfeld center as endomorphisms of the regular bimodule,
with the pointwise order on transformations. -/
def regularCenter (S : Alg P) : Center (EndMonoidal S) ≌ S.regularEnd :=
  (drinfeldEquivalence S).trans (regularEquivalence S)

instance regularCenter_braided (S : Alg P) : (regularCenter S).functor.Braided :=
  inferInstanceAs ((drinfeldEquivalence S).functor ⋙ (regularEquivalence S).functor).Braided

theorem regularCenter_apply (X : Center (EndMonoidal S)) (t : S ⟶ S) :
    ((regularCenter S).functor.obj X).val t = t ≫ X.1 := rfl

end CatLib.TwoCategory.Gray.Ordered.Alg
