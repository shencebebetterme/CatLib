/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:59:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeCounit

/-! # The Hom formula forced by balanced descent -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory Limits ModuleInternalHom
open scoped MonoidalRightAction MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {C M N P : Type*} [Category* C] [Category* M] [Category* N] [Category* P]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [RightRigidCategory C] (R : BalancedBifunctor C M N P)
    {m : N} {H : N → C} (t : ∀ n, ModuleInternalHom C m n (H n))

include t in
theorem contraction_of_counit (G : P ⥤ M) (e : R.postcompose G ≅ homPair (M := M) t)
    (b : G ⋙ R.atObject m ⟶ 𝟭 P)
    (β : ∀ y n, b.app (R.toFunctor.obj (y,n)) =
      (R.atObject m).map (e.hom.hom.app (y,n)) ≫ R.evaluationMap t y n)
    (x y : M) (n : N) :
    Function.Surjective (fun g : x ⟶ y ⊙ᵣ H n => R.contract _ g (t n).eval) := by
  intro f
  let V := R.atObject m
  let a := R.toFunctor.obj (x,m)
  let z := R.toFunctor.obj (y,n)
  let E := (forget.mapIso e).app (x,m)
  obtain ⟨u,hu⟩ := R.contraction_identity t x
  let l : x ⟶ G.obj a := u ≫ E.inv
  have id : V.map l ≫ b.app a = 𝟙 a := by
    rw [β]
    change V.map (u ≫ E.inv) ≫ V.map E.hom ≫ _ = _
    rw [← Category.assoc,← V.map_comp,Category.assoc,E.inv_hom_id]
    erw [Category.comp_id]
    exact hu
  have nat : V.map (G.map f) ≫ b.app z = b.app a ≫ f := b.naturality f
  refine ⟨l ≫ G.map f ≫ e.hom.hom.app (y,n),?_⟩
  change V.map (l ≫ G.map f ≫ e.hom.hom.app (y,n)) ≫ R.evaluationMap t y n = f
  rw [V.map_comp l,V.map_comp (G.map f),Category.assoc,Category.assoc]
  erw [← β y n,nat,← Category.assoc,id,
    Category.id_comp]

variable {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P]
    [Linear k M] [Linear k N] [Linear k P] (S : RightExactBalancedFunctor C M N P k)

include t in
/-- Maps between pure tensors factor by evaluation. Only the two
universal tests with targets M and P are needed. -/
theorem contraction_of_universal (right : rightExactBalanced C M N M k (homPair (M := M) t))
    (ess : (relativeDeligneRestriction M k S).EssSurj)
    (full : (relativeDeligneRestriction P k S).Full) (x y : M) (n : N) :
    Function.Surjective (fun g : x ⟶ y ⊙ᵣ H n => S.obj.contract _ g (t n).eval) := by
  let K : RightExactBalancedFunctor C M N M k := ⟨_,right⟩
  obtain ⟨G,⟨φ⟩⟩ := ess.mem_essImage K
  let e : S.obj.postcompose G.obj ≅ homPair (M := M) t := (rightExactBalanced C M N M k).ι.mapIso φ
  let V := S.obj.atObject m
  let F : RightExactLinearFunctor k P P :=
    ⟨G.obj ⋙ V,rightExactLinear_comp k P G.property (S.property.1 m)⟩
  let I : RightExactLinearFunctor k P P :=
    ⟨𝟭 P,inferInstanceAs (PreservesFiniteColimits (𝟭 P)),inferInstance⟩
  let J := relativeDeligneRestriction P k S
  let α : J.obj F ⟶ J.obj I := ObjectProperty.homMk
    ((postcomposition V).map e.hom ≫ S.obj.evaluation t)
  obtain ⟨b,hb⟩ := J.map_surjective α
  refine S.obj.contraction_of_counit t G.obj e b.hom ?_ x y n
  exact fun y n => congrArg (fun g : J.obj F ⟶ J.obj I => g.hom.hom.app (y,n)) hb

end CatLib.BalancedBifunctor
