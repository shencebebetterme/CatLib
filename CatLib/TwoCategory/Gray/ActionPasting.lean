/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Gray.TensorActions
public import CatLib.TwoCategory.Gray.ActionInterchange

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
/-! # Pasting with the inverse interchanger -/

namespace CategoryTheory.Bicategory

universe w v u

namespace TensorActions

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : TensorActions B)

/-- Tensoring on the left with the identity object does nothing to a 1-morphism. -/
theorem tensorLeft_unit_obj {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorLeft M.tensorUnit).obj f) f :=
  obj_heq_of_heq (M.tensorObj_unit_left X) (M.tensorObj_unit_left Y) (M.tensorLeft_unit X Y) f

/-- Tensoring on the left with the identity object does nothing to a 2-morphism. -/
theorem tensorLeft_unit_map {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorLeft M.tensorUnit).map α) α :=
  map_heq_of_heq (M.tensorObj_unit_left X) (M.tensorObj_unit_left Y) (M.tensorLeft_unit X Y) α

/-- Tensoring on the right with the identity object does nothing to a 1-morphism. -/
theorem tensorRight_unit_obj {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorRight M.tensorUnit).obj f) f :=
  obj_heq_of_heq (M.tensorObj_unit_right X) (M.tensorObj_unit_right Y) (M.tensorRight_unit X Y) f

/-- Tensoring on the right with the identity object does nothing to a 2-morphism. -/
theorem tensorRight_unit_map {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorRight M.tensorUnit).map α) α :=
  map_heq_of_heq (M.tensorObj_unit_right X) (M.tensorObj_unit_right Y) (M.tensorRight_unit X Y) α

/-- Tensoring a 1-morphism on the left with `A'` and then with `A` is tensoring it with
`A ⊗ A'`. -/
theorem tensorLeft_tensorLeft_obj (A A' : B) {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorLeft A).obj ((M.tensorLeft A').obj f))
      ((M.tensorLeft (M.tensorObj A A')).obj f) :=
  obj_heq_of_heq (M.tensorObj_assoc A A' X).symm (M.tensorObj_assoc A A' Y).symm
    (M.tensorLeft_tensorLeft A A' X Y) f

/-- Tensoring a 2-morphism on the left with `A'` and then with `A` is tensoring it with
`A ⊗ A'`. -/
theorem tensorLeft_tensorLeft_map (A A' : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorLeft A).map ((M.tensorLeft A').map α))
      ((M.tensorLeft (M.tensorObj A A')).map α) :=
  map_heq_of_heq (M.tensorObj_assoc A A' X).symm (M.tensorObj_assoc A A' Y).symm
    (M.tensorLeft_tensorLeft A A' X Y) α

/-- Tensoring a 1-morphism on the right with `A` and then with `A'` is tensoring it with
`A ⊗ A'`. -/
theorem tensorRight_tensorRight_obj (A A' : B) {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorRight A').obj ((M.tensorRight A).obj f))
      ((M.tensorRight (M.tensorObj A A')).obj f) :=
  obj_heq_of_heq (M.tensorObj_assoc X A A') (M.tensorObj_assoc Y A A')
    (M.tensorRight_tensorRight A A' X Y) f

/-- Tensoring a 2-morphism on the right with `A` and then with `A'` is tensoring it with
`A ⊗ A'`. -/
theorem tensorRight_tensorRight_map (A A' : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorRight A').map ((M.tensorRight A).map α))
      ((M.tensorRight (M.tensorObj A A')).map α) :=
  map_heq_of_heq (M.tensorObj_assoc X A A') (M.tensorObj_assoc Y A A')
    (M.tensorRight_tensorRight A A' X Y) α

/-- Tensoring a 1-morphism on the left and on the right can be done in either order. -/
theorem tensorLeft_tensorRight_obj (A A' : B) {X Y : B} (f : X ⟶ Y) :
    HEq ((M.tensorLeft A).obj ((M.tensorRight A').obj f))
      ((M.tensorRight A').obj ((M.tensorLeft A).obj f)) :=
  obj_heq_of_heq (M.tensorObj_assoc A X A').symm (M.tensorObj_assoc A Y A').symm
    (M.tensorLeft_tensorRight A A' X Y) f

/-- Tensoring a 2-morphism on the left and on the right can be done in either order. -/
theorem tensorLeft_tensorRight_map (A A' : B) {X Y : B} {f g : X ⟶ Y} (α : f ⟶ g) :
    HEq ((M.tensorLeft A).map ((M.tensorRight A').map α))
      ((M.tensorRight A').map ((M.tensorLeft A).map α)) :=
  map_heq_of_heq (M.tensorObj_assoc A X A').symm (M.tensorObj_assoc A Y A').symm
    (M.tensorLeft_tensorRight A A' X Y) α

/-- Tensoring on the left takes the identity 1-morphism of an equality of objects to that of
the equality of the tensor products. -/
theorem tensorLeft_eqToHom (A : B) {X Y : B} (h : X = Y) :
    (M.tensorLeft A).obj (eqToHom h) = eqToHom (congrArg (M.tensorObj A) h) := by
  subst h
  exact M.tensorLeft_id A X

/-- Tensoring on the right takes the identity 1-morphism of an equality of objects to that of
the equality of the tensor products. -/
theorem tensorRight_eqToHom (A : B) {X Y : B} (h : X = Y) :
    (M.tensorRight A).obj (eqToHom h) = eqToHom (congrArg (fun Z => M.tensorObj Z A) h) := by
  subst h
  exact M.tensorRight_id A X

/-- Tensoring a 1-morphism on the left with `A'` and then with `A` is tensoring it with
`A ⊗ A'`, as an equality of 1-morphisms along the associativity of the tensor product of
objects. -/
theorem tensorLeft_tensorLeft_obj_eq (A A' : B) {X Y : B} (f : X ⟶ Y) :
    (M.tensorLeft A).obj ((M.tensorLeft A').obj f) =
      eqToHom (M.tensorObj_assoc A A' X).symm ≫ (M.tensorLeft (M.tensorObj A A')).obj f ≫
        eqToHom (M.tensorObj_assoc A A' Y) :=
  (conj_eqToHom_iff_heq _ _ (M.tensorObj_assoc A A' X).symm (M.tensorObj_assoc A A' Y).symm).mpr
    (M.tensorLeft_tensorLeft_obj A A' f)

/-- Tensoring a 1-morphism on the right with `A` and then with `A'` is tensoring it with
`A ⊗ A'`, as an equality of 1-morphisms along the associativity of the tensor product of
objects. -/
theorem tensorRight_tensorRight_obj_eq (A A' : B) {X Y : B} (f : X ⟶ Y) :
    (M.tensorRight A').obj ((M.tensorRight A).obj f) =
      eqToHom (M.tensorObj_assoc X A A') ≫ (M.tensorRight (M.tensorObj A A')).obj f ≫
        eqToHom (M.tensorObj_assoc Y A A').symm :=
  (conj_eqToHom_iff_heq _ _ (M.tensorObj_assoc X A A') (M.tensorObj_assoc Y A A')).mpr
    (M.tensorRight_tensorRight_obj A A' f)

/-- Tensoring a 1-morphism on the left and on the right can be done in either order, as an
equality of 1-morphisms along the associativity of the tensor product of objects. -/
theorem tensorLeft_tensorRight_obj_eq (A A' : B) {X Y : B} (f : X ⟶ Y) :
    (M.tensorLeft A).obj ((M.tensorRight A').obj f) =
      eqToHom (M.tensorObj_assoc A X A').symm ≫ (M.tensorRight A').obj ((M.tensorLeft A).obj f) ≫
        eqToHom (M.tensorObj_assoc A Y A') :=
  (conj_eqToHom_iff_heq _ _ (M.tensorObj_assoc A X A').symm (M.tensorObj_assoc A Y A').symm).mpr
    (M.tensorLeft_tensorRight_obj A A' f)

theorem interchange_id_left (A : B) {X X' : B} (g : X ⟶ X') :
    (M.interchange (𝟙 A) g).hom = eqToHom (by
      rw [M.tensorRight_id, M.tensorRight_id, Strict.comp_id, Strict.id_comp]) := by
  rw [interchange, Iso.symm_hom, ← cancel_epi (M.interchanger (𝟙 A) g).hom,
    Iso.hom_inv_id, M.interchanger_id_left]
  simp

theorem interchange_id_right {A A' : B} (f : A ⟶ A') (X : B) :
    (M.interchange f (𝟙 X)).hom = eqToHom (by
      rw [M.tensorLeft_id, M.tensorLeft_id, Strict.comp_id, Strict.id_comp]) := by
  rw [interchange, Iso.symm_hom, ← cancel_epi (M.interchanger f (𝟙 X)).hom,
    Iso.hom_inv_id, M.interchanger_id_right]
  simp

theorem interchange_comp_left {A A' A'' X X' : B} (f : A ⟶ A') (f' : A' ⟶ A'') (g : X ⟶ X') :
    (M.interchange (f ≫ f') g).hom = eqToHom (by rw [M.tensorRight_comp]) ≫ (α_ _ _ _).inv ≫
      ((M.interchange f g).hom ▷ (M.tensorRight X').obj f') ≫ (α_ _ _ _).hom ≫
      ((M.tensorRight X).obj f ◁ (M.interchange f' g).hom) ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [M.tensorRight_comp]) := by
  simp only [interchange, Iso.symm_hom]
  rw [← cancel_epi (M.interchanger (f ≫ f') g).hom, Iso.hom_inv_id, M.interchanger_comp_left]
  simp

theorem interchange_comp_right {A A' X X' X'' : B} (f : A ⟶ A') (g : X ⟶ X') (g' : X' ⟶ X'') :
    (M.interchange f (g ≫ g')).hom = eqToHom (by rw [M.tensorLeft_comp]) ≫ (α_ _ _ _).hom ≫
      ((M.tensorLeft A).obj g ◁ (M.interchange f g').hom) ≫ (α_ _ _ _).inv ≫
      ((M.interchange f g).hom ▷ (M.tensorLeft A').obj g') ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [M.tensorLeft_comp]) := by
  simp only [interchange, Iso.symm_hom]
  rw [← cancel_epi (M.interchanger f (g ≫ g')).hom, Iso.hom_inv_id, M.interchanger_comp_right]
  simp

theorem interchange_naturality_left {A A' X X' : B} {f f' : A ⟶ A'} (α : f ⟶ f') (g : X ⟶ X') :
    ((M.tensorLeft A).obj g ◁ (M.tensorRight X').map α) ≫ (M.interchange f' g).hom =
      (M.interchange f g).hom ≫ ((M.tensorRight X).map α ▷ (M.tensorLeft A').obj g) := by
  simp only [interchange, Iso.symm_hom]
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (M.interchanger_naturality_left α g).symm

theorem interchange_naturality_right {A A' X X' : B} (f : A ⟶ A') {g g' : X ⟶ X'} (β : g ⟶ g') :
    ((M.tensorLeft A).map β ▷ (M.tensorRight X').obj f) ≫ (M.interchange f g').hom =
      (M.interchange f g).hom ≫ ((M.tensorRight X).obj f ◁ (M.tensorLeft A').map β) := by
  simp only [interchange, Iso.symm_hom]
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (M.interchanger_naturality_right f β).symm

theorem interchange_tensorLeft (A : B) {X X' Y Y' : B} (g : X ⟶ X') (h : Y ⟶ Y') :
    HEq (M.interchange ((M.tensorLeft A).obj g) h).hom ((M.tensorLeft A).map (M.interchange g h).hom) := by
    refine (inv_heq_of_hom_heq (M.tensorObj_assoc A X Y) (M.tensorObj_assoc A X' Y') ?_ ?_
      (M.interchanger ((M.tensorLeft A).obj g) h) ((M.tensorLeft A).mapIso (M.interchanger g h))
      (M.tensorLeft_interchange A g h).symm)
    · rw [M.tensorLeft_comp]
      exact comp_heq_comp (M.tensorObj_assoc A X Y) (M.tensorObj_assoc A X' Y)
        (M.tensorObj_assoc A X' Y') (M.tensorLeft_tensorRight_obj A Y g).symm
        (M.tensorLeft_tensorLeft_obj A X' h).symm
    · rw [M.tensorLeft_comp]
      exact comp_heq_comp (M.tensorObj_assoc A X Y) (M.tensorObj_assoc A X Y')
        (M.tensorObj_assoc A X' Y') (M.tensorLeft_tensorLeft_obj A X h).symm
        (M.tensorLeft_tensorRight_obj A Y' g).symm

theorem interchange_tensorRight_tensorLeft (X : B) {A A' Y Y' : B} (f : A ⟶ A') (h : Y ⟶ Y') :
    HEq (M.interchange ((M.tensorRight X).obj f) h).hom (M.interchange f ((M.tensorLeft X).obj h)).hom := by
    refine inv_heq_of_hom_heq (M.tensorObj_assoc A X Y) (M.tensorObj_assoc A' X Y') ?_ ?_
      (M.interchanger ((M.tensorRight X).obj f) h) (M.interchanger f ((M.tensorLeft X).obj h))
      (M.interchanger_middle X f h)
    · exact comp_heq_comp (M.tensorObj_assoc A X Y) (M.tensorObj_assoc A' X Y)
        (M.tensorObj_assoc A' X Y') (M.tensorRight_tensorRight_obj X Y f)
        (M.tensorLeft_tensorLeft_obj A' X h).symm
    · exact comp_heq_comp (M.tensorObj_assoc A X Y) (M.tensorObj_assoc A X Y')
        (M.tensorObj_assoc A' X Y') (M.tensorLeft_tensorLeft_obj A X h).symm
        (M.tensorRight_tensorRight_obj X Y' f)

theorem interchange_tensorRight (C : B) {A A' X X' : B} (f : A ⟶ A') (g : X ⟶ X') :
    HEq (M.interchange f ((M.tensorRight C).obj g)).hom ((M.tensorRight C).map (M.interchange f g).hom) := by
    refine (inv_heq_of_hom_heq (M.tensorObj_assoc A X C).symm (M.tensorObj_assoc A' X' C).symm
      ?_ ?_ (M.interchanger f ((M.tensorRight C).obj g))
      ((M.tensorRight C).mapIso (M.interchanger f g)) (M.tensorRight_interchange C f g).symm)
    · rw [M.tensorRight_comp]
      exact comp_heq_comp (M.tensorObj_assoc A X C).symm (M.tensorObj_assoc A' X C).symm
        (M.tensorObj_assoc A' X' C).symm (M.tensorRight_tensorRight_obj X C f).symm
        (M.tensorLeft_tensorRight_obj A' C g)
    · rw [M.tensorRight_comp]
      exact comp_heq_comp (M.tensorObj_assoc A X C).symm (M.tensorObj_assoc A X' C).symm
        (M.tensorObj_assoc A' X' C).symm (M.tensorLeft_tensorRight_obj A C g)
        (M.tensorRight_tensorRight_obj X' C f).symm

/-- Reverse the order of tensor factors. The two actions switch sides,
and the exchange map uses the inverse interchanger with swapped arguments. -/
def reverse : TensorActions B where
  tensorObj A X := M.tensorObj X A
  tensorUnit := M.tensorUnit
  actLeft := M.actRight
  actRight := M.actLeft
  tensorObj_unit_left := M.tensorObj_unit_right
  tensorObj_unit_right := M.tensorObj_unit_left
  tensorObj_assoc A X Y := (M.tensorObj_assoc Y X A).symm
  tensorLeft_unit := M.tensorRight_unit
  tensorRight_unit := M.tensorLeft_unit
  tensorLeft_tensorLeft A A' := M.tensorRight_tensorRight A' A
  tensorRight_tensorRight A A' := M.tensorLeft_tensorLeft A' A
  tensorLeft_tensorRight A A' X Y := (M.tensorLeft_tensorRight A' A X Y).symm
  interchanger f g := M.interchange g f
  interchanger_comp_left f f' g := M.interchange_comp_right g f f'
  interchanger_comp_right f g g' := M.interchange_comp_left g g' f
  interchanger_naturality_left α g := M.interchange_naturality_right g α
  interchanger_naturality_right f _ _ β := M.interchange_naturality_left β f
  tensorLeft_interchange c _ _ _ _ f g := (M.interchange_tensorRight c g f).symm
  tensorRight_interchange c _ _ _ _ f g := (M.interchange_tensorLeft c g f).symm
  interchanger_middle c _ _ _ _ f g := (M.interchange_tensorRight_tensorLeft c g f).symm

@[simp] theorem reverse_reverse : M.reverse.reverse = M := rfl

end TensorActions
end CategoryTheory.Bicategory
