/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:13:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Quotient

/-! # Balanced domains and element formulas for the four Hopf tests -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Balanced
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory ModuleEilenbergWatts
open scoped ModuleCat
universe u v
open scoped TensorProduct
open MulOpposite
variable {k R B : Type u} [CommRing k] [Ring R] [Ring B] [Algebra k R] [Algebra k B]
variable {c : Frame k R B} [MonoidalCategory (ModuleCat.{u} B)]
namespace Base
variable (w : Base c)
local notation "G" => regular B
local notation "I" => 𝟙_ (ModuleCat B)


def d : G ⟶ G ⊗ G := elementEquiv _ ((w.prod G G).pair (1 : B) (1 : B))

theorem pure_map {X Y : ModuleCat.{u} B} (x : X) (y : Y) :
    elementEquiv _ ((w.prod X Y).pair x y) =
      w.d ≫ (elementEquiv X x ⊗ₘ elementEquiv Y y) := by
  rw [d,element_post,w.natural]
  change _ = elementEquiv _ ((w.prod X Y).pair ((1 : B) • x) ((1 : B) • y))
  rw [one_smul,one_smul]

variable (T : Monad (ModuleCat.{u} B)) [IsBimonad T] [T.toFunctor.Additive]
local notation "A" => T.obj G

omit [IsBimonad T] in
theorem domains [T.toFunctor.IsLeftAdjoint] :
    Tensor c.r (right c.r T.toFunctor) (incl T.toFunctor ((w.prod G A).pair (1 : B))) ∧
    Tensor (fun a : Rᵐᵒᵖ => c.l a.unop)
      (right (fun a : Rᵐᵒᵖ => c.l a.unop) T.toFunctor)
      (incl T.toFunctor ((w.prod A G).pair.flip (1 : B))) ∧
    Tensor (id : B → B) (right id T.toFunctor) (incl T.toFunctor ((w.prod I A).pair (w.unit 1))) ∧
    Tensor (id : B → B) (right id T.toFunctor)
      (incl T.toFunctor ((w.prod A I).pair.flip (w.unit 1))) :=
  ⟨(w.prod G A).free.induce,(w.prod A G).free_op.induce,
    (w.free_left A).induce,(w.free_right A).induce⟩


open Functor.OplaxMonoidal

def Δ : A ⟶ A ⊗ A := T.map w.d ≫ δ T.toFunctor G G

theorem map_left {X : ModuleCat.{u} B} (x : X) (b : A) :
    incl T.toFunctor ((w.prod X A).pair x) b ≫ leftFusion T X G =
      w.Δ T ≫ (T.map (elementEquiv X x) ⊗ₘ Fibre.extend T (elementEquiv A b)) := by
  change T.map (elementEquiv _ ((w.prod X A).pair x b)) ≫ _ = _
  rw [w.pure_map]
  unfold Δ leftFusion Fibre.extend
  erw [T.map_comp,assoc,← δ_natural_assoc T.toFunctor,
    tensorHom_comp_whiskerLeft,assoc]

theorem map_right {Y : ModuleCat.{u} B} (y : Y) (b : A) :
    incl T.toFunctor ((w.prod A Y).pair.flip y) b ≫ rightFusion T G Y =
      w.Δ T ≫ (Fibre.extend T (elementEquiv A b) ⊗ₘ T.map (elementEquiv Y y)) := by
  change T.map (elementEquiv _ ((w.prod A Y).pair b y)) ≫ _ = _
  rw [w.pure_map]
  unfold Δ rightFusion Fibre.extend
  erw [T.map_comp,assoc,← δ_natural_assoc T.toFunctor,
    tensorHom_comp_whiskerRight,assoc]

omit [MonoidalCategory (ModuleCat.{u} B)] in
theorem element_one : elementEquiv G (1 : B) = 𝟙 G :=
  ModuleCat.hom_ext (LinearMap.ext fun a => mul_one (a : B))

theorem formulas (b : A) :
    let m := Fibre.extend T (elementEquiv A b)
    (incl T.toFunctor ((w.prod G A).pair (1 : B)) b ≫ leftFusion T G G =
      w.Δ T ≫ (𝟙 A ⊗ₘ m)) ∧
    (incl T.toFunctor ((w.prod A G).pair.flip (1 : B)) b ≫ rightFusion T G G =
      w.Δ T ≫ (m ⊗ₘ 𝟙 A)) ∧
    (incl T.toFunctor ((w.prod I A).pair (w.unit 1)) b ≫ leftFusion T I G =
      w.Δ T ≫ (T.map w.π ⊗ₘ m)) ∧
    (incl T.toFunctor ((w.prod A I).pair.flip (w.unit 1)) b ≫ rightFusion T G I =
      w.Δ T ≫ (m ⊗ₘ T.map w.π)) := by
  refine ⟨?_,?_,w.map_left T (w.unit 1) b,w.map_right T (w.unit 1) b⟩
  · rw [w.map_left,element_one,T.map_id]
  · rw [w.map_right,element_one,T.map_id]

end Base
end CatLib.Bimonad.Balanced
