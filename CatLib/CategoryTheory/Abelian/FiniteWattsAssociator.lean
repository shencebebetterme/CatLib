/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:54:27 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsUnit

/-! # Reassociation of pure tensors for the transported bimodule tensor -/
@[expose] public section
noncomputable section
namespace CatLib.FiniteEilenbergWatts
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory
universe u
open scoped ModuleCat
variable {k R : Type u} [Field k] [Ring R] [Algebra k R] [FiniteDimensional k R]
    [IsNoetherianRing R] (M N P : FiniteBimodule k R)
local notation "E" => evaluationEquivalence k R
local notation "L" => regular R
local notation "J" => 𝟙_ (FiniteBimodule k R)

local notation "TM" => CategoryTheory.Functor.obj (tensorFunctor k R) M
local notation "TN" => CategoryTheory.Functor.obj (tensorFunctor k R) N
local notation "TP" => CategoryTheory.Functor.obj (tensorFunctor k R) P

omit [FiniteDimensional k R] in
theorem rex_assoc (F G H : RightExactEnd k R) (X : FGModuleCat.{u} R) :
    (α_ F G H).hom.hom.app X = 𝟙 (F.obj.obj (G.obj.obj (H.obj.obj X))) := by
  change 𝟙 _ ≫ 𝟙 _ ≫ F.obj.map (𝟙 _) = _
  erw [F.obj.map_id,id_comp,id_comp]
  rfl

theorem assoc_hom :
    (α_ M N P).hom.hom =
      ((E).unitInv.app (TM ⊗ TN)).hom.app ((run P).obj (L)) ≫
        (run M).map (((E).unit.app (TN ⊗ TP)).hom.app (L)) := by
  change ((E).unitInv.app (TM ⊗ TN)).hom.app ((run P).obj (L)) ≫
    (α_ TM TN TP).hom.hom.app (L) ≫ (run M).map (((E).unit.app (TN ⊗ TP)).hom.app (L)) = _
  erw [rex_assoc,id_comp]

theorem point_pair (x : M.V) (y : N.V) :
    point (M ⊗ N) (pair M N x y) = point M x ≫ (run M).map (point N y) ≫
      ((E).unit.app (TM ⊗ TN)).hom.app (L) := by
  erw [point_image (TM ⊗ TN),pair_eq,assoc]

theorem assoc_pair (x : M.V) (y : N.V) (z : P.V) :
    (α_ M N P).hom.hom.hom.hom (pair (M ⊗ N) P (pair M N x y) z) =
      pair M (N ⊗ P) x (pair N P y z) := by
  apply (element _).injective
  rw [← element_comp,pair_eq,pair_eq,assoc_hom,point_pair,point_pair]
  let G := TM ⊗ TN
  let α := ((E).unitIso.app G).hom.hom
  let β := ((E).unitIso.app G).inv.hom
  have t : α.app (L) ≫ β.app (L) = 𝟙 _ :=
    NatTrans.congr_app (congrArg (fun f : G ⟶ G => f.hom) ((E).unitIso.app G).hom_inv_id) _
  simp only [assoc]
  erw [β.naturality_assoc,← assoc (α.app (L)),t,id_comp]
  simp only [(run M).map_comp]
  rfl

end CatLib.FiniteEilenbergWatts
