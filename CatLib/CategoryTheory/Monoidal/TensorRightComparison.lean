/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:44:50 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.End

/-! # Morphisms between chosen composites of right tensor functors

A presentation of F by X is an isomorphism F ≅ (- ⊗ X). Transport
along these isomorphisms commutes with composition, tensor product and
linear combinations. The maps below also identify different brackets
of a composite, whose underlying functors are definitionally equal.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorRightComparison
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {F G H : C ⥤ C} {X Y Z : C}
local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight

abbrev unit (C : Type*) [Category* C] [MonoidalCategory C] :
    𝟭 C ≅ tensorRight (𝟙_ C) := (rightUnitorNatIso C).symm

abbrev atom (X : C) : tensorRight X ≅ tensorRight X := Iso.refl _

variable (u : F ≅ tensorRight X) (v : G ≅ tensorRight Y) (w : H ≅ tensorRight Z)

/-- Presentation of a composite by the tensor product of the parameters. -/
def prod : F ⋙ G ≅ tensorRight (X ⊗ Y) :=
  Functor.isoWhiskerLeft F v ≪≫ Functor.isoWhiskerRight u (tensorRight Y) ≪≫
    (tensorRightTensor X Y).symm

@[reassoc]
theorem prod_hom (T : C) : (prod u v).hom.app T =
    v.hom.app (F.obj T) ≫ u.hom.app T ▷ Y ≫ (α_ T X Y).hom := rfl

/-- The natural transformation attached to a map on the parameters. -/
def transport (f : X ⟶ Y) : F ⟶ G :=
  u.hom ≫ (tensoringRight C).map f ≫ v.inv

@[reassoc]
theorem app (f : X ⟶ Y) (T : C) :
    (transport u v f).app T = u.hom.app T ≫ T ◁ f ≫ v.inv.app T := rfl

@[reassoc]
theorem square (f : X ⟶ Y) (T : C) :
    (transport u v f).app T ≫ v.hom.app T = u.hom.app T ≫ T ◁ f := by
  simp [app]

theorem of_square {f : X ⟶ Y} {b : F ⟶ G}
    (h : ∀ T, b.app T ≫ v.hom.app T = u.hom.app T ≫ T ◁ f) :
    b = transport u v f := by
  ext T
  exact (cancel_mono (v.hom.app T)).mp ((h T).trans (square u v f T).symm)

theorem injective : Function.Injective (transport u v) := by
  intro f g h
  have t := congrArg (fun a => NatTrans.app a (𝟙_ C) ≫ v.hom.app (𝟙_ C)) h
  simp only [square,cancel_epi] at t
  apply (cancel_epi (λ_ X).hom).mp
  rw [← leftUnitor_naturality,t,leftUnitor_naturality]

@[simp]
theorem identity : transport u u (𝟙 X) = 𝟙 F := by simp [transport]

theorem compose (f : X ⟶ Y) (g : Y ⟶ Z) :
    transport u v f ≫ transport v w g = transport u w (f ≫ g) := by
  simp [transport]

theorem right (f : X ⟶ Y) :
    transport u v f ▷ₜ H = transport (prod u w) (prod v w) (f ▷ Z) := by
  apply of_square
  intro T
  simp only [Functor.whiskerRight_app,prod_hom]
  erw [w.hom.naturality_assoc,← comp_whiskerRight_assoc,square,comp_whiskerRight,
    Category.assoc,associator_naturality_middle,Category.assoc,Category.assoc]

theorem left (f : X ⟶ Y) :
    H ◁ₜ transport u v f = transport (prod w u) (prod w v) (Z ◁ f) := by
  apply of_square
  intro T
  simp only [Functor.whiskerLeft_app,prod_hom]
  erw [square_assoc,whisker_exchange_assoc,associator_naturality_right,assoc,assoc]

theorem association :
    transport (prod (prod u v) w) (prod u (prod v w)) (α_ X Y Z).hom = 𝟙 _ := by
  symm
  apply of_square
  intro T
  simp only [NatTrans.id_app,id_comp,prod_hom,Functor.comp_obj,comp_whiskerRight,assoc]
  erw [← associator_naturality_left_assoc,pentagon]
  rfl

theorem left_unit : transport (prod (unit C) u) u (λ_ X).hom = 𝟙 _ := by
  symm
  apply of_square
  intro T
  change 𝟙 _ ≫ u.hom.app T = (u.hom.app T ≫ (ρ_ T).inv ▷ X ≫ (α_ T _ X).hom) ≫ T ◁ (λ_ X).hom
  erw [id_comp,assoc,assoc,triangle,← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,comp_id]

theorem right_unit : transport (prod u (unit C)) u (ρ_ X).hom = 𝟙 _ := by
  symm
  apply of_square
  intro T
  change 𝟙 _ ≫ u.hom.app T = ((ρ_ (F.obj T)).inv ≫ u.hom.app T ▷ _ ≫ (α_ T X _).hom) ≫ T ◁ (ρ_ X).hom
  rw [id_comp,assoc,assoc,← rightUnitor_tensor_hom]
  simp

theorem association_inv :
    transport (prod u (prod v w)) (prod (prod u v) w) (α_ X Y Z).inv = 𝟙 _ := by
  have l := compose (prod u (prod v w)) (prod (prod u v) w) (prod u (prod v w))
    (α_ X Y Z).inv (α_ X Y Z).hom
  erw [association,Iso.inv_hom_id,identity,comp_id] at l
  exact l

theorem left_unit_inv : transport u (prod (unit C) u) (λ_ X).inv = 𝟙 _ := by
  have l := compose u (prod (unit C) u) u (λ_ X).inv (λ_ X).hom
  erw [left_unit,Iso.inv_hom_id,identity,comp_id] at l
  exact l

theorem right_unit_inv : transport u (prod u (unit C)) (ρ_ X).inv = 𝟙 _ := by
  have l := compose u (prod u (unit C)) u (ρ_ X).inv (ρ_ X).hom
  erw [right_unit,Iso.inv_hom_id,identity,comp_id] at l
  exact l

/-- Transporting a split inclusion preserves the specified projection. -/
def retract (d : Retract X Y) : Retract F G where
  i := transport u v d.i
  r := transport v u d.r
  retract := by rw [compose,d.retract,identity]

/-- The transport of an isomorphism. -/
def iso (e : X ≅ Y) : F ≅ G where
  hom := transport u v e.hom
  inv := transport v u e.inv
  hom_inv_id := by rw [compose,e.hom_inv_id,identity]
  inv_hom_id := by rw [compose,e.inv_hom_id,identity]

variable [Preadditive C] [MonoidalPreadditive C]
    {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

@[simp]
theorem zero : transport u v 0 = 0 := by
  ext T
  simp [app]

theorem add (f g : X ⟶ Y) :
    transport u v (f + g) = transport u v f + transport u v g := by
  ext T
  simp [app,Preadditive.comp_add,Preadditive.add_comp]

theorem smul (r : k) (f : X ⟶ Y) :
    transport u v (r • f) = r • transport u v f := by
  ext T
  simp [app,Linear.comp_smul,Linear.smul_comp]

end CatLib.TensorRightComparison
