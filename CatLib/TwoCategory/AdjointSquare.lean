/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:16:31 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.MateEquivalence

/-! # Transporting a square of left adjoints across equivalences

If the vertical edges are equivalences, a comparison of the horizontal
left adjoints gives an invertible comparison of their right adjoints.
-/

@[expose] public section
namespace CategoryTheory.Bicategory
variable {B : Type*} [Bicategory B] {A A' X X' : B}
    {f : A ⟶ X} {r : X ⟶ A} {g : A' ⟶ X'} {s : X' ⟶ A'}
    (a : f ⊣ r) (b : g ⊣ s)

/-- The mate correspondence is natural in both vertical sides. In
particular, a commuting square of 2-cells remains commutative under
passage from the left adjoints to the right adjoints. -/
theorem mateEquiv_naturality {U U' : A ⟶ A'} {V V' : X ⟶ X'}
    {h : U ≫ g ⟶ f ≫ V} {h' : U' ≫ g ⟶ f ≫ V'} (u : U ⟶ U') (v : V ⟶ V')
    (comm : u ▷ g ≫ h' = h ≫ f ◁ v) :
    r ◁ u ≫ mateEquiv a b h' = mateEquiv a b h ≫ v ▷ s := by
  calc
    _ = 𝟙 _ ⊗≫ r ◁ (u ▷ 𝟙 _ ≫ U' ◁ b.unit) ⊗≫
        r ◁ h' ▷ s ⊗≫ a.counit ▷ V' ▷ s ⊗≫ 𝟙 _ := by
      rw [mateEquiv_apply']
      bicategory
    _ = mateEquiv a b (u ▷ g ≫ h') := by
      rw [← whisker_exchange, mateEquiv_apply']
      bicategory
    _ = mateEquiv a b (h ≫ f ◁ v) := by rw [comm]
    _ = 𝟙 _ ⊗≫ r ◁ U ◁ b.unit ⊗≫ r ◁ h ▷ s ⊗≫
        ((r ≫ f) ◁ v ≫ a.counit ▷ V') ▷ s ⊗≫ 𝟙 _ := by
      rw [mateEquiv_apply']
      bicategory
    _ = _ := by
      rw [whisker_exchange, mateEquiv_apply']
      bicategory

/-- Take the mate of the comparison of left adjoints. The vertical sides
are equivalences, so the mate is itself invertible. -/
noncomputable def Adjunction.rightIsoOfSquare (U : Equivalence A A') (V : Equivalence X X')
    (h : U.hom ≫ g ≅ f ≫ V.hom) : r ≫ U.hom ≅ V.hom ≫ s :=
  let := isIso_mateEquiv a b (g := U.hom) (h := V.hom) ⟨U.inv, ⟨U.unit⟩, ⟨U.counit⟩⟩
    ⟨V.inv, ⟨V.unit⟩, ⟨V.counit⟩⟩ h.hom
  asIso (mateEquiv a b h.hom)

end CategoryTheory.Bicategory
