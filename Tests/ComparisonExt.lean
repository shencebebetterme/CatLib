import CatLib.TQFT.ComparisonExt

/-! # Detecting equality of monoidal comparisons on generating objects -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

-- A single pairing suffices, even with no rigid category instance on either side.
example {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (X Y : C) [ExactPairing X Y]
    (α β : F ⟶ G) [α.IsMonoidal] [β.IsMonoidal] (h : α.app X = β.app X) :
    α.app Y = β.app Y :=
  MonoidalComparison.app_eq_of_pairing α X Y β h

variable {ι : Type*} {Q : Word ι → Word ι → Type*} {R : Planar.Rules Q}
  {F G : Presented R ⥤ D} [F.Monoidal] [G.Monoidal]

-- Upward components detect all transformations, including on nested downward words.
example (α β : F ⟶ G) [α.IsMonoidal] [β.IsMonoidal]
    (h : ∀ a : ι, α.app ⟨.of (.up a)⟩ = β.app ⟨.of (.up a)⟩) (a b : ι) :
    let X : Presented R := ⟨.tensor (.of (.down a)) (.tensor .unit (.of (.down b)))⟩
    α.app X = β.app X := by
  rw [Presented.monoidalNatTrans_ext α β h]

-- An automorphism fixing each generating color is the identity.
example (e : F ≅ F) [e.hom.IsMonoidal] (h : ∀ a : ι, e.hom.app ⟨.of (.up a)⟩ = 𝟙 _) :
    e = Iso.refl F := by
  have : (Iso.refl F).hom.IsMonoidal := inferInstanceAs (𝟙 F : F ⟶ F).IsMonoidal
  exact Presented.monoidalIso_ext e (Iso.refl F) h

-- Any monoidal comparison between interpretations is automatically invertible.
example (α : F ⟶ G) [α.IsMonoidal] : IsIso α :=
  MonoidalComparison.isIso_of_leftRigid α

-- The empty generating family leaves only composites of units.
example [IsEmpty ι] (α β : F ⟶ G) [α.IsMonoidal] [β.IsMonoidal] : α = β :=
  Presented.monoidalNatTrans_ext α β (fun a => isEmptyElim a)

#print axioms MonoidalComparison.inverse_of_preserves_pairing
#print axioms MonoidalComparison.cup
#print axioms MonoidalComparison.cap
#print axioms MonoidalComparison.app_eq_of_pairing
#print axioms MonoidalComparison.isIso_of_leftRigid
#print axioms Presented.monoidalNatTrans_ext
#print axioms Presented.monoidalIso_ext
