/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:13:26 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.RetractExtension
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Testing functors on generators up to retracts

To work with a family of objects, take the category induced by the
family. In particular a family coming from a functor need not be full
or injective on objects. Naturality must hold for *all* maps between
the generators. We include the product construction for bifunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

/-- Every object is a retract of one of the indicated generators. -/
def GeneratesByRetracts {I B : Type*} [Category* B] (J : I → B) : Prop :=
  ∀ X, ∃ i, Nonempty (Retract X (J i))

namespace GeneratesByRetracts
variable {I B E : Type*} [Category* B] [Category* E] {J : I → B} (d : GeneratesByRetracts J)
    {F H : B ⥤ E}

include d in
theorem prod {K D : Type*} [Category* D] {L : K → D} (e : GeneratesByRetracts L) :
    GeneratesByRetracts (fun p : I × K => (J p.1,L p.2)) := by
  rintro ⟨X,Y⟩
  obtain ⟨i,⟨r⟩⟩ := d X
  obtain ⟨j,⟨s⟩⟩ := e Y
  exact ⟨(i,j),⟨⟨r.i ×ₘ s.i, r.r ×ₘ s.r, by ext <;> simp⟩⟩⟩

include d in
/-- Equality of natural transformations can be tested on the generators. -/
theorem ext {α β : F ⟶ H} (h : ∀ i, α.app (J i) = β.app (J i)) : α = β :=
  RetractExtension.hom_ext (inducedFunctor J) d h

variable (a : ∀ i, F.obj (J i) ≅ H.obj (J i))
    (comm : ∀ {i j} (f : J i ⟶ J j), F.map f ≫ (a j).hom = (a i).hom ≫ H.map f)

include d comm in
/-- Extend a natural family of isomorphisms from all generators. -/
def extendIso : F ≅ H :=
  (RetractExtension.fullyFaithful (inducedFunctor J) (fullyFaithfulInducedFunctor J) d E).preimageIso
    (NatIso.ofComponents a fun f => comm f.hom)

@[simp] theorem extendIso_hom (i : I) : (d.extendIso a comm).hom.app (J i) = (a i).hom :=
  RetractExtension.extendNat_app (inducedFunctor J) (fullyFaithfulInducedFunctor J) d
    (G := F) (H := H) (show inducedFunctor J ⋙ F ≅ inducedFunctor J ⋙ H from NatIso.ofComponents a fun f => comm f.hom).hom i

@[simp] theorem extendIso_inv (i : I) : (d.extendIso a comm).inv.app (J i) = (a i).inv := by
  apply (cancel_epi ((d.extendIso a comm).hom.app (J i))).mp
  rw [Iso.hom_inv_id_app, extendIso_hom, Iso.hom_inv_id]

end GeneratesByRetracts
end CatLib
