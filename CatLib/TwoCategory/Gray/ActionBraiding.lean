/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Gray.ActionInterchange
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
/-! # The braided category of endomorphisms of the unit of a Gray monoid -/

namespace CategoryTheory.Bicategory.TensorActions

section
universe w v u
def endUnitTransport {B : Type u} [Bicategory.{w, v} B] {u X : B} (f g : u ⟶ u)
    (hX : X = u) (R L : (u ⟶ u) ⥤ (X ⟶ X)) (hR : HEq R (𝟭 (u ⟶ u))) (hL : HEq L (𝟭 (u ⟶ u)))
    (e : R.obj f ≫ L.obj g ≅ L.obj g ≫ R.obj f) : f ≫ g ≅ g ≫ f := by
  subst hX
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hL
  exact e

private theorem endUnitTransport_hom {B : Type u} [Bicategory.{w, v} B] {u X : B}
    (f g : u ⟶ u) (hX : X = u) (R L : (u ⟶ u) ⥤ (X ⟶ X)) (hR : HEq R (𝟭 (u ⟶ u)))
    (hL : HEq L (𝟭 (u ⟶ u))) (e : R.obj f ≫ L.obj g ≅ L.obj g ≫ R.obj f) :
    HEq (endUnitTransport f g hX R L hR hL e).hom e.hom := by
  subst hX
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hL
  rfl

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : TensorActions B)

def endUnitBraiding (f g : M.tensorUnit ⟶ M.tensorUnit) : f ≫ g ≅ g ≫ f :=
  endUnitTransport f g (M.tensorObj_unit_left _) _ _ (M.tensorRight_unit _ _)
    (M.tensorLeft_unit _ _) (M.interchanger f g)

theorem endUnitBraiding_hom (f g : M.tensorUnit ⟶ M.tensorUnit) :
    HEq (M.endUnitBraiding f g).hom (M.interchanger f g).hom :=
  endUnitTransport_hom _ _ _ _ _ _ _ _

end


open MonoidalOpposite

universe w v u

/-- Laws of a family `β` of 2-cells `f ≫ g ≅ g ≫ f` on the endomorphisms of an object `u`, read
off from a family `e` with the same laws after two functors `R` and `L` which are equal to the
identity functor up to an equality of objects `X = u`: naturality in each argument, the inverse
2-cells, and the value on a composite in each argument. -/
theorem transport_laws {B : Type u} [Bicategory.{w, v} B] {u X : B} (hX : X = u)
    (R L : (u ⟶ u) ⥤ (X ⟶ X)) (hR : HEq R (𝟭 (u ⟶ u))) (hL : HEq L (𝟭 (u ⟶ u)))
    (e : ∀ f g : u ⟶ u, R.obj f ≫ L.obj g ≅ L.obj g ≫ R.obj f)
    (β : ∀ f g : u ⟶ u, f ≫ g ≅ g ≫ f) (hβ : ∀ f g, HEq (β f g).hom (e f g).hom)
    (hRc : ∀ f f' : u ⟶ u, R.obj (f ≫ f') = R.obj f ≫ R.obj f')
    (hLc : ∀ g g' : u ⟶ u, L.obj (g ≫ g') = L.obj g ≫ L.obj g')
    (n₁ : ∀ {f f' : u ⟶ u} (η : f ⟶ f') (g : u ⟶ u),
      (R.map η ▷ L.obj g) ≫ (e f' g).hom = (e f g).hom ≫ (L.obj g ◁ R.map η))
    (n₂ : ∀ (f : u ⟶ u) {g g' : u ⟶ u} (θ : g ⟶ g'),
      (R.obj f ◁ L.map θ) ≫ (e f g').hom = (e f g).hom ≫ (L.map θ ▷ R.obj f))
    (c₁ : ∀ f f' g : u ⟶ u, (e (f ≫ f') g).hom =
      eqToHom (congrArg (· ≫ L.obj g) (hRc f f')) ≫ (α_ (R.obj f) (R.obj f') (L.obj g)).hom ≫
        (R.obj f ◁ (e f' g).hom) ≫ (α_ (R.obj f) (L.obj g) (R.obj f')).inv ≫
        ((e f g).hom ▷ R.obj f') ≫ (α_ (L.obj g) (R.obj f) (R.obj f')).hom ≫
        eqToHom (congrArg (L.obj g ≫ ·) (hRc f f').symm))
    (c₂ : ∀ f g g' : u ⟶ u, (e f (g ≫ g')).hom =
      eqToHom (congrArg (R.obj f ≫ ·) (hLc g g')) ≫ (α_ (R.obj f) (L.obj g) (L.obj g')).inv ≫
        ((e f g).hom ▷ L.obj g') ≫ (α_ (L.obj g) (R.obj f) (L.obj g')).hom ≫
        (L.obj g ◁ (e f g').hom) ≫ (α_ (L.obj g) (L.obj g') (R.obj f)).inv ≫
        eqToHom (congrArg (· ≫ R.obj f) (hLc g g').symm)) :
    (∀ {f f' : u ⟶ u} (η : f ⟶ f') (g : u ⟶ u),
      (η ▷ g) ≫ (β f' g).hom = (β f g).hom ≫ (g ◁ η)) ∧
    (∀ (f : u ⟶ u) {g g' : u ⟶ u} (θ : g ⟶ g'),
      (f ◁ θ) ≫ (β f g').hom = (β f g).hom ≫ (θ ▷ f)) ∧
    (∀ f g : u ⟶ u, HEq (β f g).inv (e f g).inv) ∧
    (∀ f f' g : u ⟶ u, (β (f ≫ f') g).hom =
      (α_ f f' g).hom ≫ (f ◁ (β f' g).hom) ≫ (α_ f g f').inv ≫ ((β f g).hom ▷ f') ≫
        (α_ g f f').hom) ∧
    ∀ f g g' : u ⟶ u, (β f (g ≫ g')).hom =
      (α_ f g g').inv ≫ ((β f g).hom ▷ g') ≫ (α_ g f g').hom ≫ (g ◁ (β f g').hom) ≫
        (α_ g g' f).inv := by
  subst hX
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hL
  have hβ' : ∀ f g, β f g = e f g := fun f g => Iso.ext (eq_of_heq (hβ f g))
  obtain rfl : β = e := funext fun f => funext fun g => hβ' f g
  refine ⟨fun η g => n₁ η g, fun f _ _ θ => n₂ f θ, fun f g => HEq.rfl, fun f f' g => ?_,
    fun f g g' => ?_⟩
  · have h : (β (f ≫ f') g).hom = eqToHom rfl ≫ (α_ f f' g).hom ≫ (f ◁ (β f' g).hom) ≫
        (α_ f g f').inv ≫ ((β f g).hom ▷ f') ≫ (α_ g f f').hom ≫ eqToHom rfl := c₁ f f' g
    simpa using h
  · have h : (β f (g ≫ g')).hom = eqToHom rfl ≫ (α_ f g g').inv ≫ ((β f g).hom ▷ g') ≫
        (α_ g f g').hom ≫ (g ◁ (β f g').hom) ≫ (α_ g g' f).inv ≫ eqToHom rfl := c₂ f g g'
    simpa using h

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : TensorActions B)

/-- The laws of the interchanger isomorphisms of a Gray monoid on the endomorphisms of its unit
object. -/
theorem endUnitBraiding_laws :
    (∀ {f f' : M.tensorUnit ⟶ M.tensorUnit} (η : f ⟶ f') (g : M.tensorUnit ⟶ M.tensorUnit),
      (η ▷ g) ≫ (M.endUnitBraiding f' g).hom = (M.endUnitBraiding f g).hom ≫ (g ◁ η)) ∧
    (∀ (f : M.tensorUnit ⟶ M.tensorUnit) {g g' : M.tensorUnit ⟶ M.tensorUnit} (θ : g ⟶ g'),
      (f ◁ θ) ≫ (M.endUnitBraiding f g').hom = (M.endUnitBraiding f g).hom ≫ (θ ▷ f)) ∧
    (∀ f g : M.tensorUnit ⟶ M.tensorUnit,
      HEq (M.endUnitBraiding f g).inv (M.interchanger f g).inv) ∧
    (∀ f f' g : M.tensorUnit ⟶ M.tensorUnit, (M.endUnitBraiding (f ≫ f') g).hom =
      (α_ f f' g).hom ≫ (f ◁ (M.endUnitBraiding f' g).hom) ≫ (α_ f g f').inv ≫
        ((M.endUnitBraiding f g).hom ▷ f') ≫ (α_ g f f').hom) ∧
    ∀ f g g' : M.tensorUnit ⟶ M.tensorUnit, (M.endUnitBraiding f (g ≫ g')).hom =
      (α_ f g g').inv ≫ ((M.endUnitBraiding f g).hom ▷ g') ≫ (α_ g f g').hom ≫
        (g ◁ (M.endUnitBraiding f g').hom) ≫ (α_ g g' f).inv :=
  transport_laws (M.tensorObj_unit_left _) (M.tensorRight M.tensorUnit)
    (M.tensorLeft M.tensorUnit) (M.tensorRight_unit _ _) (M.tensorLeft_unit _ _)
    (fun f g => M.interchanger f g) M.endUnitBraiding M.endUnitBraiding_hom
    (fun f f' => M.tensorRight_comp _ f f') (fun g g' => M.tensorLeft_comp _ g g')
    (fun η g => M.interchanger_naturality_left η g)
    (fun f _ _ θ => M.interchanger_naturality_right f θ)
    (fun f f' g => M.interchanger_comp_left f f' g)
    (fun f g g' => M.interchanger_comp_right f g g')

/-- The inverse of the braiding of the endomorphisms of the unit object of a Gray monoid is the
inverse of the interchanger isomorphism. -/
theorem endUnitBraiding_inv (f g : M.tensorUnit ⟶ M.tensorUnit) :
    HEq (M.endUnitBraiding f g).inv (M.interchanger f g).inv :=
  M.endUnitBraiding_laws.2.2.1 f g

/-- The interchanger isomorphisms `f ≫ g ≅ g ≫ f` of a Gray monoid `M` on the endomorphisms of
its unit object are a braiding of their monoidal category, in which the tensor product of `f`
and `g` is `f ≫ g`. -/
abbrev endUnitInterchangeBraided : BraidedCategory (EndMonoidal M.tensorUnit) where
  braiding f g := M.endUnitBraiding f g
  braiding_naturality_right f _ _ θ := M.endUnitBraiding_laws.2.1 f θ
  braiding_naturality_left η g := M.endUnitBraiding_laws.1 η g
  hexagon_forward f g h := by
    change (α_ f g h).hom ≫ (M.endUnitBraiding f (g ≫ h)).hom ≫ (α_ g h f).hom =
      ((M.endUnitBraiding f g).hom ▷ h) ≫ (α_ g f h).hom ≫ (g ◁ (M.endUnitBraiding f h).hom)
    rw [M.endUnitBraiding_laws.2.2.2.2 f g h]
    simp
  hexagon_reverse f g h := by
    change (α_ f g h).inv ≫ (M.endUnitBraiding (f ≫ g) h).hom ≫ (α_ h f g).inv =
      (f ◁ (M.endUnitBraiding g h).hom) ≫ (α_ f h g).inv ≫ ((M.endUnitBraiding f h).hom ▷ g)
    rw [M.endUnitBraiding_laws.2.2.2.1 f g h]
    simp

end CategoryTheory.Bicategory.TensorActions
