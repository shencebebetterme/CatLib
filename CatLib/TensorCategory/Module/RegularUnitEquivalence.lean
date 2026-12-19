/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:27:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneRegular

/-! # Unit insertion in arbitrary regular relative products -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Limits MonoidalCategory
open scoped Classical CategoryTheory.Prod
universe v
set_option backward.isDefEq.respectTransparency false
open scoped MonoidalRightAction
open BalancedBifunctor
variable {k : Type v} [Field k] {A B P : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} P]
    [Abelian A] [Linear k A] [MonoidalCategory A]
    [Abelian B] [Linear k B] [MonoidalRightAction A B] [Abelian P] [Linear k P]
    (S : RelativeDeligneTensorProduct.{v,v+1} (C := A) (M := B) (N := A) (P := P) k)
    (r : rightExactBilinear k B A B (regularTensor A B).toFunctor)

include r in
/-- In any realization of B ⊠_A A, insertion of the tensor unit
into the second variable is an equivalence. -/
theorem atUnit_equivalence : S.tensor.obj.atUnit.IsEquivalence := by
  let R := regularRight k A B r
  let e := R.comparison S
  let t := (BalancedBifunctor.forget.mapIso (R.comparisonTensorIso S))
  let u : R.tensor.obj.atUnit ⋙ e.functor ≅ e.functor :=
    NatIso.ofComponents (fun b => e.functor.mapIso (ρᵣ[A] b)) (by
      intro b c f
      change e.functor.map (f ⊙ᵣₘ 𝟙 _) ≫ e.functor.map _ = e.functor.map _ ≫ e.functor.map f
      rw [MonoidalRightAction.actionHom_id,← e.functor.map_comp,← e.functor.map_comp]
      exact congrArg e.functor.map (MonoidalRightAction.actionUnitIso_hom_naturality (C := A) f).symm)
  let w : e.functor ≅ S.tensor.obj.atUnit :=
    u.symm ≪≫ Functor.isoWhiskerLeft (Prod.sectL B (𝟙_ A)) t
  exact (Functor.isEquivalence_iff_of_iso w).mp inferInstance

variable {E Q : Type (v+1)} [Category.{v} E] [Category.{v} Q] [Abelian E] [Linear k E]
    [MonoidalRightAction A E] [Abelian Q] [Linear k Q]
    (T : RelativeDeligneTensorProduct.{v,v+1} (C := A) (M := E) (N := A) (P := Q) k)

/-- On the two regular relative products, the arrow induced by
F × id is conjugate to F, naturally on the whole first factor. -/
def atUnit_square (F : B ⥤ E) (L : P ⥤ Q)
    (w : S.tensor.obj.toFunctor ⋙ L ≅ F.prod (𝟭 A) ⋙ T.tensor.obj.toFunctor) :
    S.tensor.obj.atUnit ⋙ L ≅ F ⋙ T.tensor.obj.atUnit :=
  Functor.isoWhiskerLeft (Prod.sectL B (𝟙_ A)) w

end CatLib.RelativeDeligneTensorProduct
