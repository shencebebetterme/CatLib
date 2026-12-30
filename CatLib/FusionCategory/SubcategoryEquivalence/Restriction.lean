/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:24:18 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryEquivalence
public import CatLib.FusionCategory.ImageEquivalence

/-! # Restriction of a tensor equivalence to a fusion subcategory

The preimage in the subcategory lattice has the expected universal
property on objects. In particular, a tensor equivalence of ambient
categories induces a tensor equivalence between the corresponding
full subcategories. A given braiding is preserved as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory FusionImage
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (E : C ≌ D)
    [E.functor.Additive] [E.functor.Linear k]

section Monoidal
variable [E.functor.Monoidal] (S : ClosedSimpleClasses k D)
local notation "T" => comapEquivalence k E S
local notation "F" => ObjectProperty.ι (property (T)) ⋙ E.functor

theorem comap_essImage (Y : D) : S.property Y ↔ (F).essImage Y := by
  constructor
  · intro h
    have mem := (comapEquivalence_property k E S (E.inverse.obj Y)).mpr
      (S.property.prop_of_iso (E.counitIso.app Y).symm h)
    exact ⟨⟨_,mem⟩,⟨E.counitIso.app Y⟩⟩
  · rintro ⟨X,⟨e⟩⟩
    exact S.property.prop_of_iso e ((comapEquivalence_property k E S X.obj).mp X.property)

/-- The equivalence on the full inverse image of a subcategory. -/
def restrictEquivalence : (T).Category ≌ S.Category := by
  let ff := (T).property.fullyFaithfulι.comp E.fullyFaithfulFunctor
  let := throughEquivalence k (F) ff S (comap_essImage k E S)
  exact (through k (F) S (comap_essImage k E S)).asEquivalence

local notation "R" => restrictEquivalence k E S
local notation "P" => through k (F) S (comap_essImage k E S)

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

instance : (R).functor.Additive := inferInstanceAs (P).Additive
instance : (R).functor.Linear k := inferInstanceAs ((P).Linear k)

instance : (R).functor.Monoidal := inferInstanceAs (P).Monoidal

end Monoidal

instance [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    [BraidedCategory C] [BraidedCategory D] [E.functor.Braided] (S : ClosedSimpleClasses k D) :
    (restrictEquivalence k E S).functor.Braided :=
  throughBraided k _ S (comap_essImage k E S)

end CatLib.ClosedSimpleClasses
