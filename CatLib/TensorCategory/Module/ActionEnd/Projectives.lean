/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:53:51 +08:00
-/
module

public import CatLib.TensorCategory.Center.InductionRanks
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.CategoryTheory.Abelian.RightExactFunctorSums

/-! # Projectives in the category of right exact functors -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] {M N : Type*} [Category* M] [Category* N]
    [Abelian M] [Abelian N] [Linear k M] [Linear k N] [LocallyFinite k M]

/-- Over a splitting field, a right exact functor which is exact and takes
simples to projectives is projective in Rex. Use one lift per simple. -/
theorem projective_rex (P : SimpleProjectiveCovers M) (split : IsSplit k M)
    (F : RightExactLinearFunctor k M N) [PreservesFiniteLimits F.obj]
    (proj : ∀ i : SimpleClass M, Projective (F.obj.obj i.rep)) : Projective F where
  factors {L G} f p ep := by
    let : PreservesFiniteColimits F.obj := F.property.1
    let : F.obj.Linear k := F.property.2
    let : F.obj.Additive := rightExactFunctor_le_additiveFunctor M N _ F.property.1
    let φ (X : RightExactLinearFunctor k M N) :=
      let : X.obj.Linear k := X.property.2
      let : X.obj.Additive := rightExactFunctor_le_additiveFunctor M N _ X.property.1
      P.natTransEquiv k split F.obj X.obj proj
    have epi (i : SimpleClass M) : Epi (p.hom.app (P.obj i)) :=
      ((rightExactLinear k M N).ι ⋙ (evaluation M N).obj (P.obj i)).map_epi p
    let a := fun i => Projective.factorThru (φ G f.hom i) (p.hom.app (P.obj i))
    let b := (φ L).symm a
    refine ⟨ObjectProperty.homMk b, ?_⟩
    apply ObjectProperty.hom_ext
    apply (φ G).injective
    funext i
    have e : φ L b i = a i := congrFun ((φ L).apply_symm_apply a) i
    let := (P.isCover i).epi
    let := proj i
    let q := Projective.factorThru (𝟙 (F.obj.obj i.rep)) (F.obj.map (P.π i))
    change q ≫ b.app (P.obj i) ≫ p.hom.app (P.obj i) = φ G f.hom i
    rw [← assoc]
    exact (congrArg (· ≫ p.hom.app (P.obj i)) e).trans (Projective.factorThru_comp _ _)
end

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

/-- The action functor with codomain Rex(M). -/
def action : C ⥤ RightExactLinearFunctor k M M :=
  (rightExactLinear k M M).lift (curriedAction C M)
    (fun X => ⟨(actionLeft_exact X).2, LinearModuleCategory.linear_left X⟩)

/-- The forward implication of Lemma 3.2. -/
theorem projective_action [FiniteAbelianCategory k M] (split : IsSplit k M)
    (ex : IsExactModuleAction C M) (P : C) [hp : Projective P] :
    Projective ((action k C M).obj P) := by
  let : PreservesFiniteLimits ((action k C M).obj P).obj := (actionLeft_exact P).1
  exact projective_rex k (SimpleProjectiveCovers.choose k M) split _ fun i => ex P hp i.rep

end CatLib.ActionEnd
