/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCentralTranslation
public import CatLib.TensorCategory.Module.BalancedCharge
public import CatLib.TensorCategory.Module.RegularColineatorMaps

/-! # Central translations respect products and maps

The translation by a tensor product is the composite of the translations.
Both colineators are respected. For the inner action this is the tensor
compatibility of the comparison on a single component.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory OrthogonalSum MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {P : PicardMultiplication k G C} {a : P.Reassociation}

variable (P) in
def translateMap {S T : C} (f : S ⟶ T) : P.translateLeft S ⟶ P.translateLeft T where
  app X := (P.tag X.degree).map (f ⊵ₗ X.obj)
  naturality := by
    intro X Y u
    induction u using OrthogonalSum.hom_induction with
    | zero X Y => simp
    | @single g x y u =>
      have e : S ⊴ₗ u ≫ f ⊵ₗ y = f ⊵ₗ x ≫ T ⊴ₗ u := by
        rw [← id_actionHom, ← actionHom_id, ← actionHom_id, ← id_actionHom,
          ← actionHom_comp,← actionHom_comp]
        simp
      have r := congrArg (P.tag g).map e
      rw [Functor.map_comp,Functor.map_comp] at r
      exact r

variable (P) in
def translateProduct (S T : C) :
    P.translateLeft (S ⊗ T) ≅ P.translateLeft T ⋙ P.translateLeft S :=
  NatIso.ofComponents (fun X => (P.tag X.degree).mapIso (αₗ S T X.obj)) (by
    intro X Y u
    induction u using OrthogonalSum.hom_induction with
    | zero X Y => simp
    | @single g x y u =>
      have e : (S ⊗ T) ⊴ₗ u ≫ (αₗ S T y).hom = (αₗ S T x).hom ≫ S ⊴ₗ T ⊴ₗ u := by
        rw [tensor_actionHomRight,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
      have r := congrArg (P.tag g).map e
      rw [Functor.map_comp,Functor.map_comp] at r
      exact r)

namespace CompatibleReassociation
variable [IsAlgClosed k] (h : P.CompatibleReassociation a)
    (j : (P.homogeneousGrading a).Correction) (b : P.NeutralCharge)
local notation "D" S:max => TensorReassociation.BalancedMove.colineators
  (h.correctedMove j S) (h.swap j b S) (h.swap_contracts j b S)

theorem middle_tag (T : C) (g l : G) (x : (P.piece g).carrier) (y : (P.piece l).carrier) :
    ((D T).left ((P.tag g).obj x) ((P.tag l).obj y)).hom =
      (P.tag (g*l)).map ((P.product g l).outer.carry y (b.iso g T x).hom) := by
  rw [BalancedBifunctor.OuterActions.carry, Functor.map_comp, Functor.map_comp,
    ← P.tag_right a (b.iso g T x).hom y]
  rfl

def centralMap {S T : C} (f : S ⟶ T) :
    h.centralTranslation j b S ⟶ h.centralTranslation j b T :=
  (D S).map (D T) (P.translateMap f)
    (by
      rintro ⟨g,x⟩ ⟨l,y⟩
      have e := congrArg (P.tag (g*l)).map
        ((P.product g l).outer.carry_map y f _ _ (b.charge g f x)).symm
      rw [Functor.map_comp,Functor.map_comp,← P.tag_left a x (f ⊵ₗ y),← h.middle_tag j b S,
        ← h.middle_tag j b T] at e
      exact e)
    (by
      rintro ⟨g,x⟩ ⟨l,y⟩
      let V := P.product g l
      let := V.outer.leftLinear y
      have e := congrArg (P.tag (g*l)).map
        (Functor.LaxLeftLinear.μₗ_naturality_left (V.tensor.obj.first y) f x).symm
      erw [Functor.map_comp,Functor.map_comp,← P.tag_right a (f ⊵ₗ x) y] at e
      exact e)

/-- Closure under composition as bimodule endofunctors. -/
def centralProduct (S T : C) :
    h.centralTranslation j b (S ⊗ T) ≅
      (h.centralTranslation j b T).comp (h.centralTranslation j b S) :=
  (D (S ⊗ T)).productIso (D S) (D T) (P.translateProduct S T)
    (by
      rintro ⟨g,x⟩ ⟨l,y⟩
      have e := congrArg (P.tag (g*l)).map
        ((P.product g l).outer.carry_tensor y _ _ _ (b.tensor g S T x)).symm
      simp only [Functor.map_comp] at e
      rw [← P.tag_left a x (αₗ S T y).hom,← h.middle_tag j b (S ⊗ T),← P.translateLeft_tag,
        ← h.middle_tag j b T,← h.middle_tag j b S] at e
      exact e)
    (by
      rintro ⟨g,x⟩ ⟨l,y⟩
      let V := P.product g l
      let := V.outer.leftLinear y
      have e := congrArg (P.tag (g*l)).map
        (Functor.LaxLeftLinear.μₗ_associativity (V.tensor.obj.first y) S T x)
      simp only [Functor.map_comp] at e
      erw [← P.tag_right a (αₗ S T x).hom y,← P.translateLeft_tag] at e
      exact e)

end CompatibleReassociation
end CatLib.PicardMultiplication
