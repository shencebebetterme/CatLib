/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:52:30 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.HomTo


/-! # Watts's Hom theorems with values in abelian groups

Use a copy of the integers in the same universe as the morphisms.
Evaluation at one intertwines the adjunction and the additive Hom functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Preadditive C]

abbrev integers := AddCommGrpCat.of (ULift.{u} ℤ)

def evalInt (X : AddCommGrpCat.{u}) : (integers ⟶ X) ≃+ X where
  toFun f := f (ULift.up 1)
  invFun x := AddCommGrpCat.ofHom
    ((zmultiplesHom X x).comp (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom)
  left_inv f := by
    ext ⟨n⟩
    change n • f (ULift.up 1) = f (ULift.up n)
    rw [← map_zsmul f.hom]
    change f (ULift.up (n • (1 : ℤ))) = _
    simp
  right_inv x := one_zsmul x
  map_add' _ _ := rfl

def homGroupIso {L : AddCommGrpCat.{u} ⥤ C} [L.Additive] {F : C ⥤ AddCommGrpCat.{u}}
    (adj : L ⊣ F) :
    preadditiveCoyoneda.obj (op (L.obj integers)) ≅ F :=
  NatIso.ofComponents (fun X => AddEquiv.toAddCommGrpIso
    ((adj.homAddEquiv integers X).trans (evalInt _))) (by
    intro X Y g
    apply AddCommGrpCat.ext
    intro f
    change adj.homEquiv integers Y (f ≫ g) (ULift.up 1) =
      F.map g (adj.homEquiv integers X f (ULift.up 1))
    rw [adj.homEquiv_naturality_right]
    rfl)

def homGroupOpIso {L : AddCommGrpCat.{u} ⥤ Cᵒᵖ} [L.Additive]
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (adj : L ⊣ F) :
    preadditiveYoneda.obj (L.obj integers).unop ≅ F :=
  let e : preadditiveYoneda.obj (L.obj integers).unop ≅
      preadditiveCoyoneda.obj (op (L.obj integers)) :=
    NatIso.ofComponents (fun X => AddEquiv.toAddCommGrpIso
      (show (X.unop ⟶ (L.obj integers).unop) ≃+ (L.obj integers ⟶ X) from
        { toFun := Quiver.Hom.op
          invFun := Quiver.Hom.unop
          left_inv _ := rfl
          right_inv _ := rfl
          map_add' _ _ := rfl })) (by intros; rfl)
  e ≪≫ homGroupIso adj

theorem groups [HasLimits C] [WellPowered.{u} C] [HasCoseparator C] [HasZeroObject C]
    (G : C ⥤ AddCommGrpCat.{u}) :
    Continuous G ↔ ∃ B : C, Nonempty (G ≅ preadditiveCoyoneda.obj (op B)) := by
  constructor
  · intro h
    have := h.additive
    have := (right_iff G).mpr h
    let a := Adjunction.ofIsRightAdjoint G
    have := a.left_adjoint_additive
    exact ⟨_,⟨(homGroupIso a).symm⟩⟩
  · rintro ⟨B,⟨e⟩⟩
    rw [continuous_iff]
    exact preservesLimits_of_natIso e.symm

theorem groupsOp [HasLimits Cᵒᵖ] [WellPowered.{u} Cᵒᵖ] [HasSeparator C] [HasZeroObject C]
    (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Continuous G ↔ ∃ B : C, Nonempty (G ≅ preadditiveYoneda.obj B) := by
  constructor
  · intro h
    have := h.additive
    have := (right_iff G).mpr h
    let a := Adjunction.ofIsRightAdjoint G
    have := a.left_adjoint_additive
    exact ⟨_,⟨(homGroupOpIso a).symm⟩⟩
  · rintro ⟨B,⟨e⟩⟩
    rw [continuous_iff]
    exact preservesLimits_of_natIso e.symm

end CatLib.Watts
