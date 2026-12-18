/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:48:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeGenerator

/-! # Relative Deligne products detected by one projective generating pair -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace BalancedBifunctor
open scoped MonoidalRightAction CategoryTheory.Prod
open RightExactBilinearFunctor
universe u v
variable {k : Type*} [Field k] {C M N P D : Type*}
    [Category* C] [Category.{v} M] [Category.{v} N] [Category.{v} P] [Category.{v} D]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [Abelian M] [Abelian N] [Abelian P] [Abelian D]
    [Linear k M] [Linear k N] [Linear k P] [Linear k D]
    {R : RightExactBalancedFunctor C M N P k} {H : RightExactBalancedFunctor C M N D k}

variable {p : M} {q : N} [Projective p] [Projective q] [Projective (R.obj.toFunctor.obj (p,q))]
    (gp : GeneratesByFiniteSums p) (gq : GeneratesByFiniteSums q)
    (gs : GeneratesByFiniteSums (R.obj.toFunctor.obj (p,q))) (w : R.obj.Evaluations)

omit [Projective p] [Projective q] in
include gp gq gs w in
theorem Evaluations.restriction_bijective (F G : RightExactLinearFunctor k P D) :
    Function.Bijective ((relativeDeligneRestriction D k R).map : (F ⟶ G) → _) := by
  let J := relativeDeligneRestriction D k R
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let : G.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.property.1
  let : PreservesFiniteColimits F.obj := F.property.1
  constructor
  · intro α β h
    apply ObjectProperty.hom_ext
    apply TensorPresentation.natTrans_ext (R.obj.toFunctor.obj (p,q)) gs
    exact congrArg (fun η : J.obj F ⟶ J.obj G => η.hom.hom.app (p,q)) h
  · intro α
    let a : F.obj.obj (R.obj.toFunctor.obj (p,q)) ⟶ G.obj.obj (R.obj.toFunctor.obj (p,q)) :=
      α.hom.hom.app (p,q)
    have comm (u : R.obj.toFunctor.obj (p,q) ⟶ R.obj.toFunctor.obj (p,q)) :
        F.obj.map u ≫ a = a ≫ G.obj.map u := by
      obtain ⟨f,rfl⟩ := (w.bijective p p q q).2 u
      rw [← postcompose_contract,← postcompose_contract]
      exact α.hom.contract_naturality _ _ _
    obtain ⟨β,hβ,_⟩ := TensorPresentation.existsUnique_natTrans _ (F := F.obj) (G := G.obj) gs a comm
    refine ⟨ObjectProperty.homMk β,ObjectProperty.hom_ext _ (Hom.ext ?_)⟩
    exact natTrans_ext_on_pair gp gq (F := bilinear (J.obj F)) (G := bilinear (J.obj G)) hβ

variable [LocallyFinite k P]
include gp gq gs w in
/-- The evaluation formula on pairs and a single projective generating
pair suffice even when the product category is not semisimple. -/
def Evaluations.ofGenerators :
    RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k where
  tensor := R
  universal D _ _ _ := by
    refine { faithful := ⟨fun h => (Evaluations.restriction_bijective gp gq gs w _ _).1 h⟩
             full := ⟨(Evaluations.restriction_bijective gp gq gs w _ _).2⟩
             essSurj := ⟨?_⟩ }
    intro H
    obtain ⟨F,⟨e⟩⟩ := PairMaps.lift (R := R) (H := H) (w.pairMaps H) gp gq
    exact ⟨F,⟨ObjectProperty.isoMk _ e⟩⟩

end BalancedBifunctor
end CatLib
