/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:04:11 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.Equivalence
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Bilinear tensor products and adjoint bimodules under Eilenberg–Watts -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory MonoidalCategory
open scoped ModuleCat
universe u
set_option backward.isDefEq.respectTransparency false
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

instance : MonoidalPreadditive (RightExactEnd k A) where
  whiskerLeft_zero {X Y Z} := by
    have := rightExactEnd_additive k A X
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext T
    exact X.obj.map_zero (Y.obj.obj T) (Z.obj.obj T)
  zero_whiskerRight := by intros; rfl
  whiskerLeft_add {X Y Z} f g := by
    have := rightExactEnd_additive k A X
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext T
    exact X.obj.map_add (f:=f.hom.app T) (g:=g.hom.app T)
  add_whiskerRight _ _ := rfl

instance : MonoidalLinear k (RightExactEnd k A) where
  whiskerLeft_smul X {_ _} r f := by
    have : X.obj.Linear k := X.property.1.2
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext T
    exact X.obj.map_smul r (f.hom.app T)
  smul_whiskerRight _ {_ _} _ _ := rfl

instance : (tensorFunctor k A).Additive := by
  let e := evaluationEquivalence k A
  have : e.functor.Additive := evaluation_additive k A
  exact e.inverse_additive

instance : MonoidalPreadditive (CentralBimodule k A) :=
  monoidalPreadditive_of_faithful (tensorFunctor k A)

instance : MonoidalLinear k (CentralBimodule k A) :=
  MonoidalLinear.ofFaithful k (tensorFunctor k A)

theorem assoc_hom (F G H : RightExactEnd k A) (X : ModuleCat.{u} A) :
    (α_ F G H).hom.hom.app X = 𝟙 (F.obj.obj (G.obj.obj (H.obj.obj X))) := by
  change (𝟙 _ ≫ 𝟙 _) ≫ F.obj.map (𝟙 _) = _
  simp
  rfl

theorem assoc_inv (F G H : RightExactEnd k A) (X : ModuleCat.{u} A) :
    (α_ F G H).inv.hom.app X = 𝟙 (F.obj.obj (G.obj.obj (H.obj.obj X))) := by
  change F.obj.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp
  rfl

theorem unit_left (F : RightExactEnd k A) (X : ModuleCat.{u} A) :
    (λ_ F).hom.hom.app X = 𝟙 (F.obj.obj X) := by
  change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 (F.obj.obj X)
  simp

theorem unit_right (F : RightExactEnd k A) (X : ModuleCat.{u} A) :
    (ρ_ F).hom.hom.app X = 𝟙 (F.obj.obj X) := by
  change (F.obj.map (𝟙 X) ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp

theorem unit_left_inv (F : RightExactEnd k A) (X : ModuleCat.{u} A) :
    (λ_ F).inv.hom.app X = 𝟙 (F.obj.obj X) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 (F.obj.obj X)
  simp

theorem unit_right_inv (F : RightExactEnd k A) (X : ModuleCat.{u} A) :
    (ρ_ F).inv.hom.app X = 𝟙 (F.obj.obj X) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ F.obj.map (𝟙 X) = _
  simp

/-- Composition in this monoidal category applies the right factor first. -/
@[instance_reducible] def endPairing {F G : RightExactEnd k A} (a : G.obj ⊣ F.obj) :
    ExactPairing F G where
  coevaluation' := ObjectProperty.homMk a.unit
  evaluation' := ObjectProperty.homMk a.counit
  evaluation_coevaluation' := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    change a.unit.app (F.obj.obj X) ≫ (α_ F G F).hom.hom.app X ≫ F.obj.map (a.counit.app X) =
      (λ_ F).hom.hom.app X ≫ (ρ_ F).inv.hom.app X
    rw [assoc_hom,unit_left,unit_right_inv]
    erw [Category.id_comp,Category.id_comp]
    exact a.right_triangle_components X
  coevaluation_evaluation' := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    change G.obj.map (a.unit.app X) ≫ (α_ G F G).inv.hom.app X ≫ a.counit.app (G.obj.obj X) =
      (ρ_ G).hom.hom.app X ≫ (λ_ G).inv.hom.app X
    rw [assoc_inv,unit_right,unit_left_inv]
    erw [Category.id_comp,Category.id_comp]
    exact a.left_triangle_components X

@[instance_reducible] def coefficientPairing {F G : RightExactEnd k A} (a : G.obj ⊣ F.obj) :
    ExactPairing ((evaluation k A).obj F) ((evaluation k A).obj G) := by
  let := endPairing (F:=F) (G:=G) a
  exact mapExactPairing (evaluation k A) F G

/-- Underlying module after tensoring on the left by the coefficient of F. -/
def tensorCoefficient (F : RightExactEnd k A) (Y : CentralBimodule k A) :
    ((evaluation k A).obj F ⊗ Y).V ≅ F.obj.obj Y.V :=
  let E := evaluation k A
  let G := (tensorFunctor k A).obj Y
  let T := CentralBimodule.forget k A
  T.mapIso ((whiskerLeftIso (E.obj F) (coefficient Y)) ≪≫
    CategoryTheory.Functor.Monoidal.μIso E F G) ≪≫
    F.obj.mapIso (T.mapIso (coefficient Y).symm)

end CatLib.ModuleEilenbergWatts
