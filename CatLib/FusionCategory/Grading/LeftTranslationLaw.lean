/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:07:05 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductMarking

/-!
# The left translation isomorphism respects the action

The multiplication of two translates is calculated at the tensor unit
by the marking. The outer left lineator propagates the equality to
all homogeneous objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P : PicardMultiplication k G B} (a : P.CoherentReassociation)
local notation "J" => marking a
local notation "U" => 𝟙_ a.pieces

abbrev L (T : B) : a.pieces ⥤ a.pieces := P.translateLeft T
abbrev R (T : B) : a.pieces ⥤ a.pieces := P.translateRight T

@[reassoc] theorem leftMove_assoc (T S : B) (x y : a.pieces) :
    (a.L T).map (P.leftMove S x y) ≫ P.leftMove T ((a.L S).obj x) y ≫
      (show (a.L T).obj ((a.L S).obj x) ⟶ (a.L (T ⊗ S)).obj x from P.leftActComp T S x) ▷ y =
    P.leftActComp T S (show a.pieces from x ⊗ y) ≫ P.leftMove (T ⊗ S) x y := by
  obtain ⟨g,x⟩ := x
  obtain ⟨h,y⟩ := y
  let r := P.product g h
  let := r.outer.leftLinear y
  have t := congrArg (P.tag (g*h)).map (μₗ_associativity_inv (r.tensor.obj.first y) T S x)
  simp only [Functor.map_comp] at t
  let f := (αₗ T S x).inv
  have d := P.tag_right a.val f y
  change _ ≫ _ ≫ (P.comparisons a.val).reassociation.right ((P.tag g).map f) ((P.tag h).obj y) = _
  erw [d]
  exact t

@[reassoc] theorem leftMove_natural {T S : B} (f : T ⟶ S) (x y : a.pieces) :
    P.leftActMap f (show a.pieces from x ⊗ y) ≫ P.leftMove S x y =
    P.leftMove T x y ≫ (show (a.L T).obj x ⟶ (a.L S).obj x from P.leftActMap f x) ▷ y := by
  obtain ⟨g,x⟩ := x
  obtain ⟨h,y⟩ := y
  let r := P.product g h
  let := r.outer.leftLinear y
  have t := congrArg (P.tag (g*h)).map (μₗ_naturality_left (r.tensor.obj.first y) f x)
  simp only [Functor.map_comp] at t
  change _ = _ ≫ (P.comparisons a.val).reassociation.right ((P.tag g).map (f ⊵ₗ x)) ((P.tag h).obj y)
  rw [P.tag_right]
  exact t

@[reassoc] theorem left_natural {T S : B} (f : T ⟶ S) (x : a.pieces) :
    P.leftActMap f x ≫ (a.left S x).hom = (a.left T x).hom ≫ (J).map f ▷ x := by
  change _ ≫ (a.L S).map (λ_ x).inv ≫ P.leftMove S (U) x ≫ (a.unitMark S).hom ▷ x =
    ((a.L T).map (λ_ x).inv ≫ P.leftMove T (U) x ≫ (a.unitMark T).hom ▷ x) ≫ _
  erw [P.leftActMap_natural_assoc,a.leftMove_natural_assoc,← @comp_whiskerRight a.pieces _ _,
    a.unitMark_natural,@comp_whiskerRight a.pieces _ _,Category.assoc,Category.assoc]

@[reassoc] theorem left_assoc (T S : B) (x : a.pieces) :
    (a.L T).map (a.left S x).hom ≫ (a.left T ((J).obj S ⊗ x)).hom ≫
      (α_ ((J).obj T) ((J).obj S) x).inv ≫ (μ (J) T S) ▷ x =
    P.leftActComp T S x ≫ (a.left (T ⊗ S) x).hom := by
  let y := (J).obj S
  have h : P.leftMove T y x ≫ (a.left T y).hom ▷ x ≫ (α_ ((J).obj T) y x).hom =
      (a.left T (y ⊗ x)).hom := (a.unitMove T).leftIso_tensor (a.unitMark T) y x
  have d : P.leftMove T y x ≫ (a.L T).map (a.unitMark S).inv ▷ x =
    (a.L T).map ((a.unitMark S).inv ▷ x) ≫ P.leftMove T ((a.L S).obj (U)) x :=
    P.leftMove_first a.val T (a.unitMark S).inv x
  have z : (a.left S x).hom ≫ (a.unitMark S).inv ▷ x =
      (a.L S).map (λ_ x).inv ≫ P.leftMove S (U) x := by
    change ((a.L S).map (λ_ x).inv ≫ P.leftMove S (U) x ≫ (a.unitMark S).hom ▷ x) ≫ _ = _
    erw [Category.assoc,Category.assoc,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,Category.comp_id]
  rw [← h,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight,
    a.left_mark,comp_whiskerRight,comp_whiskerRight]
  erw [reassoc_of% d,← (a.L T).map_comp_assoc,z,(a.L T).map_comp,Category.assoc,
    a.leftMove_assoc_assoc,P.leftActComp_natural_assoc]
  rfl

end CatLib.PicardMultiplication.CoherentReassociation
