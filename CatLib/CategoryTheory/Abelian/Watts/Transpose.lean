/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:58:25 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.HomFrom


/-! # The tensor–Hom bijection from a balanced presentation

The target may be any abelian category. Right multiplication on the
regular module makes the coefficient into a right R-object.
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Abelian C]

open ModuleEilenbergWatts
variable {F : ModuleCat.{u} R ⥤ C}

variable (T : TensorPresentation (regular R) F)

/-- Convert the endomorphism ring action into an ordinary right action. -/
def tensorAction : R →+* (End T.V)ᵐᵒᵖ where
  toFun a := MulOpposite.op (T.action (End.of (rmul a)))
  map_one' := by rw [rmul_one]; exact congrArg MulOpposite.op (map_one T.action)
  map_mul' a b := by
    rw [rmul_mul]
    exact congrArg MulOpposite.op (map_mul T.action (End.of (rmul b)) (End.of (rmul a)))
  map_zero' := by rw [rmul_zero]; exact congrArg MulOpposite.op (map_zero T.action)
  map_add' a b := by
    rw [rmul_add]
    exact congrArg MulOpposite.op (map_add T.action (End.of (rmul a)) (End.of (rmul b)))

variable {X : ModuleCat.{u} R} {Y : C}

/-- Send a map out of the product to the linear map assigning it to pure tensors. -/
def transpose (g : F.obj X ⟶ Y) : X ⟶ (homFrom T.V (tensorAction T)).obj Y :=
  ModuleCat.homEquiv.symm {
    toFun x := T.pair X (element x) ≫ g
    map_add' x y := by
      change T.pair X (element (x + y)) ≫ g =
        T.pair X (element x) ≫ g + T.pair X (element y) ≫ g
      rw [← evalOne_symm, map_add, map_add, Preadditive.add_comp]
      rfl
    map_smul' a x := by
      change T.pair X (element (a • x)) ≫ g =
        (T.action (End.of (rmul a))).asHom ≫ T.pair X (element x) ≫ g
      rw [← rmul_element, T.balance, assoc] }

theorem transpose_apply (g : F.obj X ⟶ Y) (x : regular R ⟶ X) :
    transpose T g (evalOne X x) = T.pair X x ≫ g := by
  change T.pair X ((evalOne X).symm (evalOne X x)) ≫ g = _
  rw [AddEquiv.symm_apply_apply]

theorem transpose_bijective : Function.Bijective (transpose T (X := X) (Y := Y)) := by
  constructor
  · intro f g h
    apply T.hom_ext
    intro x
    rw [← transpose_apply, ← transpose_apply, h]
  · intro h
    let b : (regular R ⟶ X) →+ (T.V ⟶ Y) :=
      h.hom.toAddMonoidHom.comp (evalOne X).toAddMonoidHom
    have hb (a : regular R ⟶ regular R) (x : regular R ⟶ X) :
        b (a ≫ x) = (T.action (End.of a)).asHom ≫ b x := by
      obtain ⟨r, rfl⟩ := (evalOne (regular R)).symm.surjective a
      change h (evalOne X (rmul r ≫ x)) = r • h (evalOne X x)
      rw [evalOne_rmul]
      exact map_smul h.hom r _
    obtain ⟨g,hg,_⟩ := T.universal b hb
    refine ⟨g,ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    obtain ⟨x,rfl⟩ := (evalOne X).surjective x
    exact (transpose_apply T g x).trans (hg x)

theorem transpose_left {X' : ModuleCat.{u} R} (f : X' ⟶ X) (g : F.obj X ⟶ Y) :
    transpose T (F.map f ≫ g) = f ≫ transpose T g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x,rfl⟩ := (evalOne X').surjective x
  change transpose T (F.map f ≫ g) (evalOne X' x) = transpose T g (evalOne X (x ≫ f))
  rw [transpose_apply, transpose_apply, T.naturality, assoc]

theorem transpose_right {Y' : C} (g : F.obj X ⟶ Y) (f : Y ⟶ Y') :
    transpose T (g ≫ f) = transpose T g ≫ (homFrom T.V (tensorAction T)).map f := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x,rfl⟩ := (evalOne X).surjective x
  change transpose T (g ≫ f) (evalOne X x) = transpose T g (evalOne X x) ≫ f
  rw [transpose_apply, transpose_apply, assoc]

/-- The two naturalities of the balanced universal property give the
tensor–Hom adjunction without completeness assumptions on the target. -/
def tensorAdjunction : F ⊣ homFrom T.V (tensorAction T) :=
  Adjunction.mkOfHomEquiv {
    homEquiv X Y := Equiv.ofBijective (transpose T (X := X) (Y := Y)) (transpose_bijective T)
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply (Equiv.ofBijective (transpose T (X := X') (Y := Y)) (transpose_bijective T)).injective
      rw [Equiv.apply_symm_apply]
      change f ≫ g = transpose T (F.map f ≫ _)
      rw [transpose_left]
      exact congrArg (f ≫ ·)
        ((Equiv.ofBijective (transpose T) (transpose_bijective T)).apply_symm_apply g).symm
    homEquiv_naturality_right := transpose_right T }

theorem tensorAdjunction_apply (g : F.obj X ⟶ Y) :
    (tensorAdjunction T).homEquiv X Y g = transpose T g := by
  unfold tensorAdjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end CatLib.Watts
