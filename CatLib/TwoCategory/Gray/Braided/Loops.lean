/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:23:45 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Basic

/-! # Symmetry of the induced braiding on loops

A pseudonatural crossing whose value at the two units is the identity
interchanges the axes of the Eckmann–Hilton construction. It carries
each interchange to the inverse one. After the unit comparisons this
differs from symmetry only by two automorphisms, which cancel by
naturality of the induced braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Bicategory.Strict B] {G : MonoidStructure B}


namespace Loop

section Bicategorical
open Bicategory
omit [Bicategory.Strict B]
variable {A : B} {a f g h k l m : A ⟶ A} (e : a = 𝟙 A)

/-- Read a pseudonaturality square with identity side as a 2-isomorphism. -/
def straight (s : f ≫ a ≅ a ≫ g) : f ≅ g :=
  (ρ_ f).symm ≪≫ whiskerLeftIso f (eqToIso e).symm ≪≫ s ≪≫
    whiskerRightIso (eqToIso e) g ≪≫ λ_ g

/-- Straightening respects the naturality of the square in 2-cells. -/
theorem straight_natural (s : f ≫ a ≅ a ≫ g) (t : h ≫ a ≅ a ≫ k)
    (u : f ⟶ h) (v : g ⟶ k) (w : u ▷ a ≫ t.hom = s.hom ≫ a ◁ v) :
    u ≫ (straight e t).hom = (straight e s).hom ≫ v := by
  subst a
  simp only [straight, Iso.trans_hom, eqToIso_refl, Iso.symm_hom, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← Category.assoc (u ▷ _), w, Category.assoc, leftUnitor_naturality]

/-- Composition pastes the two straightened squares horizontally. -/
theorem straight_comp (s : f ≫ a ≅ a ≫ g) (t : h ≫ a ≅ a ≫ k)
    (r : l ≫ a ≅ a ≫ m) (p : l ≅ f ≫ h) (q : m ≅ g ≫ k)
    (w : r.hom ≫ a ◁ q.hom =
      p.hom ▷ a ≫ (α_ _ _ _).hom ≫ f ◁ t.hom ≫ (α_ _ _ _).inv ≫
        s.hom ▷ k ≫ (α_ _ _ _).hom) :
    (straight e r).hom ≫ q.hom = p.hom ≫ ((straight e s).hom ▷ h ≫ g ◁ (straight e t).hom) := by
  subst a
  simp only [straight, Iso.trans_hom, eqToIso_refl, Iso.symm_hom, Iso.refl_hom,
    Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.assoc]
  rw [← leftUnitor_naturality, ← Category.assoc r.hom, w, ← whisker_exchange]
  bicategory

end Bicategorical
end Loop

section Monoidal
open MonoidalCategory RelativeHalfBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

/-- Turning over a square reverses its two crossing isomorphisms. -/
theorem Square.flip {X Y X' Y' : C} {a : X ⊗ Y ≅ Y ⊗ X} {b : X' ⊗ Y' ≅ Y' ⊗ X'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (s : Square a b f g) : Square a.symm b.symm g f := by
  unfold Square at *
  change _ ≫ b.inv = a.inv ≫ _
  apply (cancel_epi a.hom).mp
  rw [← Category.assoc, ← s, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

variable {F : C × C ⥤ C} [F.Monoidal]
local notation "R" => Prod.sectR (𝟙_ C) C
local notation "L" => Prod.sectL C (𝟙_ C)

/-- Any pair of invertible maps carrying the interchange to the
transposed inverse suffices for symmetry. The residual automorphisms
cancel by naturality of the induced crossing. -/
theorem Unital.symmetry_of_square (U : Unital F) (X Y : C)
    (p : F.obj ((R).obj X) ≅ F.obj ((L).obj X)) (q : F.obj ((L).obj Y) ≅ F.obj ((R).obj Y))
    (s : Square (interchange F X Y) (interchange F Y X).symm p.hom q.hom) :
    (U.crossing X Y).hom ≫ (U.crossing Y X).hom = 𝟙 _ := by
  have w := (Square.inv (i := U.left.app X) (j := U.right.app Y) (U.square X Y)).comp
    (s.comp (U.square Y X).flip)
  have e := w.unique (U.natural _ _)
  exact (congrArg Iso.hom e.symm ▸ (U.crossing Y X).inv_hom_id :
    (U.crossing X Y).hom ≫ (U.crossing Y X).hom = 𝟙 _)

/-- Interchange of a composite functor is the image of interchange
through its second tensorator. -/
theorem interchange_map (T : C × C ⥤ D) [T.Monoidal] (V : D ⥤ C) [V.Monoidal]
    (X Y : C) :
    mapCrossing V (interchange T X Y) = interchange (T ⋙ V) X Y := by
  apply Iso.ext
  simp only [interchange, mapCrossing_hom, V.map_comp, Functor.comp_obj, Functor.comp_map,
    comp_μ, comp_δ, Category.assoc]

theorem map_symm_crossing (V : D ⥤ C) [V.Monoidal] {X Y : D} (a : X ⊗ Y ≅ Y ⊗ X) :
    mapCrossing V a.symm = (mapCrossing V a).symm := by
  apply Iso.ext
  simp [mapCrossing]

end Monoidal

namespace Crossing
variable (c : Crossing G) (I : B) (e : c.atPair I I = 𝟙 (G.obj I I))

local notation "F" => tensorEnd G.tensor I
local notation "J" => Bicategory.Prod.swap B B

/-- Pseudonaturality on a pair of loops gives `F(f,g) ≅ F(g,f)`. -/
def exchange (p : (I,I) ⟶ (I,I)) :
    G.tensor.map p ≅ G.tensor.map ((J).map p) :=
  Loop.straight e (c.naturality p)

/-- The exchange is natural on 2-cells. -/
theorem exchange_natural {p q : (I,I) ⟶ (I,I)} (η : p ⟶ q) :
    G.tensor.map₂ η ≫ (c.exchange I e q).hom =
      (c.exchange I e p).hom ≫ G.tensor.map₂ ((J).map₂ η) :=
  Loop.straight_natural e (c.naturality p) (c.naturality q) _ _ (c.naturality_naturality η)

section
open Bicategory

/-- Compatibility of the exchange with the two compositor cells. -/
theorem exchange_comp (p q : (I,I) ⟶ (I,I)) :
    (c.exchange I e (p ≫ q)).hom ≫ (G.tensor.mapComp ((J).map p) ((J).map q)).hom =
      (G.tensor.mapComp p q).hom ≫
        ((c.exchange I e p).hom ▷ G.tensor.map q ≫ G.tensor.map ((J).map p) ◁
          (c.exchange I e q).hom) := by
  refine Loop.straight_comp e (c.naturality p) (c.naturality q)
    (c.naturality (p ≫ q)) (G.tensor.mapComp p q)
    (G.tensor.mapComp ((J).map p) ((J).map q)) ?_
  have w := c.naturality_comp p q
  have k : (((J).toPseudofunctor.comp G.tensor).mapComp p q).hom =
      (G.tensor.mapComp ((J).map p) ((J).map q)).hom := by
    change G.tensor.map₂ (𝟙 _) ≫ _ = _
    rw [G.tensor.map₂_id, Category.id_comp]
  rw [k] at w
  exact w

end

open scoped MonoidalCategory

/-- Interchange on the two axes is carried to inverse interchange.
This step uses no unit constraints on the tensor. -/
theorem exchange_square (f g : I ⟶ I) :
    Square (interchange (F) f g) (interchange (F) g f).symm
      (c.exchange I e (𝟙 I,f)).hom (c.exchange I e (g,𝟙 I)).hom := by
  let p : (I,I) ⟶ (I,I) := (𝟙 I,f)
  let q : (I,I) ⟶ (I,I) := (g,𝟙 I)
  let u : p ≫ q ⟶ q ≫ p := (axes f g).hom
  change ((c.exchange I e p).hom ⊗ₘ (c.exchange I e q).hom) ≫
    (((G.tensor.mapComp ((J).map p) ((J).map q)).inv ≫
    G.tensor.map₂ ((J).map₂ u)) ≫ (G.tensor.mapComp ((J).map q) ((J).map p)).hom) =
    ((G.tensor.mapComp p q).inv ≫ G.tensor.map₂ u ≫ (G.tensor.mapComp q p).hom) ≫
      ((c.exchange I e q).hom ⊗ₘ (c.exchange I e p).hom)
  rw [Category.assoc (G.tensor.mapComp ((J).map p) ((J).map q)).inv]
  apply (cancel_epi (G.tensor.mapComp p q).hom).mp
  rw [← Category.assoc, Category.assoc (G.tensor.mapComp p q).inv, Iso.hom_inv_id_assoc]
  erw [← c.exchange_comp I e p q]
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← c.exchange_natural I e u,
    Category.assoc, c.exchange_comp]
  simp only [Category.assoc]
  rfl

end Crossing

namespace Crossing
variable (c : Crossing G) (h : c.atPair G.unit G.unit = 𝟙 (G.obj G.unit G.unit))

include h in
/-- A normalized pseudonatural crossing already forces double interchange
to be the identity, without the higher braiding axioms. -/
theorem loop_symmetry (f g : G.unit ⟶ G.unit) :
    (G.unitTensor.crossing f g).hom ≫ (G.unitTensor.crossing g f).hom = 𝟙 (f ≫ g) := by
  let H := changeBase (G.left_obj G.unit)
  have s := (c.exchange_square G.unit h f g).map H
  rw [interchange_map, map_symm_crossing, interchange_map] at s
  exact G.unitTensor.unitors.symmetry_of_square f g
    (H.mapIso (c.exchange G.unit h (𝟙 G.unit,f)))
    (H.mapIso (c.exchange G.unit h (g,𝟙 G.unit))) s

/-- The symmetric structure uses precisely the Eckmann–Hilton braiding. -/
@[instance_reducible] def symmetricLoops : SymmetricCategory (EndMonoidal G.unit) where
  toBraidedCategory := G.braided
  symmetry := c.loop_symmetry h

end Crossing

namespace Braiding
variable (b : Braiding G) (h : b.UnitNormalized)

include h in
/-- Unit normalization identifies the crossing of the two units with the identity. -/
theorem unit_unit : b.braid.atPair G.unit G.unit = 𝟙 (G.obj G.unit G.unit) := by
  rw [h.left]
  rfl

include h in
/-- Double braiding of two loops at the unit is trivial. -/
theorem loop_symmetry (f g : G.unit ⟶ G.unit) :
    (G.unitTensor.crossing f g).hom ≫ (G.unitTensor.crossing g f).hom = 𝟙 (f ≫ g) :=
  b.braid.loop_symmetry (b.unit_unit h) f g

/-- Endomorphisms of the unit in a normalized braided Gray monoid form
a symmetric monoidal category under horizontal composition. -/
@[instance_reducible] def symmetricLoops : SymmetricCategory (EndMonoidal G.unit) :=
  b.braid.symmetricLoops (b.unit_unit h)

/-- The underlying braiding is the one induced before choosing `b`. -/
theorem symmetricLoops_braided :
    (b.symmetricLoops h).toBraidedCategory = G.braided := rfl

end Braiding

end CatLib.TwoCategory.Gray
