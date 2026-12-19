/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:30:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteProbes
public import CatLib.TensorCategory.Module.RelativeContraction

/-! # Testing balanced evaluation by projective Hom spaces -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Opposite
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod Classical
set_option maxHeartbeats 650000
universe l v
variable {k : Type l} [Field k] {A M N P : Type*}
    [Category* A] [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [MonoidalCategory A] [MonoidalRightAction A M] [MonoidalLeftAction A N]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N] [Abelian P] [Linear k P]
set_option backward.isDefEq.respectTransparency false
open DeligneTensorProduct ModuleInternalHom
namespace BalancedBifunctor

def projectiveComparison (V : M ⥤ P) [V.Additive] [V.Linear k]
    (x : M) [Projective x] (Q : P) [Projective Q] (a : Q ⟶ V.obj x) :
    (projectiveHom k x).obj ⟶ V ⋙ (projectiveHom k Q).obj where
  app y := ModuleCat.ofHom ((Linear.leftComp k _ a).comp (V.mapLinearMap k))
  naturality {y z} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    change a ≫ V.map (g ≫ f) = (a ≫ V.map g) ≫ V.map f
    rw [V.map_comp,Category.assoc]

variable [RightRigidCategory A] (T : RightExactBalancedFunctor A M N P k)
    {m : N} {H : N → A} (t : ∀ n, ModuleInternalHom A m n (H n))
    (x : M) [Projective x] (Q : P) [Projective Q] (a : Q ⟶ T.obj.toFunctor.obj (x,m))

/-- Precompose the contraction of a pure tensor with a projective probe. -/
def scalarEvaluation :
    (homPair (M := M) t).postcompose (projectiveHom k x).obj ⟶
      T.obj.postcompose (projectiveHom k Q).obj := by
  let V := T.obj.atObject m
  let : V.Linear k := (T.property.1 m).2
  let : V.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.property.1 m).1
  exact ((homPair (M := M) t).restrict (ModuleCat.{v} k)).map (projectiveComparison (k := k) V x Q a) ≫
    (postcomposition (projectiveHom k Q).obj).map (T.obj.evaluation t)

theorem scalarEvaluation_apply (y : M) (n : N) (g : x ⟶ y ⊙ᵣ H n) :
    ((scalarEvaluation T t x Q a).hom.app (y,n)).hom g =
      a ≫ T.obj.contract _ g (t n).eval := by
  change (a ≫ (T.obj.atObject m).map g) ≫ T.obj.evaluationMap t y n = _
  exact Category.assoc _ _ _

end BalancedBifunctor
end CatLib
