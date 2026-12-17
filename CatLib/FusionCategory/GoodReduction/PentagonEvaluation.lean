/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:41:44 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PentagonPaths
public import CatLib.FusionCategory.GoodReduction.PentagonFamily

/-! # The scalar compatibility equation implies the fourth cocycle equation -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.DavydovYetter CatLib.FusionChannels
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M}

private theorem fivefold_ext (W X Y Z T : GradedVec k I) {V : GradedVec k I}
    {f g : N.tensor (N.tensor (N.tensor (N.tensor W X) Y) Z) T ⟶ V}
    (h : ∀ a b c d e o x y z i j r l
      (w : Fiber W a) (u : Fiber X b) (v : Fiber Y c) (s : Fiber Z d) (t : Fiber T e),
      component f o (N.pure _ T z e o l (N.pure _ Z y d z r
        (N.pure _ Y x c y j (N.pure W X a b x i w u) v) s) t) =
      component g o (N.pure _ T z e o l (N.pure _ Z y d z r
        (N.pure _ Y x c y j (N.pure W X a b x i w u) v) s) t)) : f = g := by
  apply Recoupling.fourfold_ext
  intro x c d e o y z j r l wu v s t
  let ins := ((N.pure _ T z e o l).flip t).comp
    (((N.pure _ Z y d z r).flip s).comp ((N.pure (N.tensor W X) Y x c y j).flip v))
  have he : (component f o).comp ins = (component g o).comp ins :=
    N.tensor_ext W X x fun a b i _ w u => h a b c d e o x y z i j r l w u v s t
  exact DFunLike.congr_fun he wu

set_option maxHeartbeats 2600000 in
/-- The six scalar equations imply the six-term identity of graded maps. -/
theorem closed_homFour (A : N.Recoupling k)
    {P : Quad I M k} (h : Supported N P) (hc : Closed A.F P)
    (W X Y Z T : GradedVec k I) :
    Rules.assocHom A (N.tensor (N.tensor W X) Y) Z T ≫ homFour N P W X Y (N.tensor Z T) +
    N.tensorHom (N.tensorHom (Rules.assocHom A W X Y) (𝟙 Z)) (𝟙 T) ≫
      homFour N P W (N.tensor X Y) Z T ≫ N.tensorHom (𝟙 W) (Rules.assocHom A X Y (N.tensor Z T)) +
    N.tensorHom (N.tensorHom (Rules.assocHom A W X Y) (𝟙 Z)) (𝟙 T) ≫
      N.tensorHom (Rules.assocHom A W (N.tensor X Y) Z) (𝟙 T) ≫
      Rules.assocHom A W (N.tensor (N.tensor X Y) Z) T ≫ N.tensorHom (𝟙 W) (homFour N P X Y Z T) =
    N.tensorHom (homFour N P W X Y Z) (𝟙 T) ≫ Rules.assocHom A W (N.tensor X (N.tensor Y Z)) T ≫
      N.tensorHom (𝟙 W) (Rules.assocHom A X (N.tensor Y Z) T) ≫
      N.tensorHom (𝟙 W) (N.tensorHom (𝟙 X) (Rules.assocHom A Y Z T)) +
    homFour N P (N.tensor W X) Y Z T ≫ Rules.assocHom A W X (N.tensor Y (N.tensor Z T)) +
    N.tensorHom (Rules.assocHom A (N.tensor W X) Y Z) (𝟙 T) ≫
      homFour N P W X (N.tensor Y Z) T ≫
      N.tensorHom (𝟙 W) (N.tensorHom (𝟙 X) (Rules.assocHom A Y Z T)) := by
  apply fivefold_ext
  intro a b c d e f x y z i j r l v₁ v₂ v₃ v₄ v₅
  simp only [component_add_apply, component_comp, Rules.tensorHom_pure, component_id,
    Rules.assocHom_pure, homFour_pure h, map_sum, _root_.map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  apply by_output
  intro s m t n u o p
  let v := N.pure W _ a u f p v₁ (N.pure X _ b t u o v₂
    (N.pure Y _ c s t n v₃ (N.pure Z T d e s m v₄ v₅)))
  have eq := congrArg (· • v) (hc a b c d e f x y z s t u i j r l m n o p)
  simpa only [v,smul_eq_mul,Finset.sum_smul,add_smul,mul_comm,mul_left_comm,mul_assoc] using eq

end CatLib.FusionMultiplicity.PentagonCoordinates
