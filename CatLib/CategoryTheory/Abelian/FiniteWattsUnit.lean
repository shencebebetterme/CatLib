/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:52:41 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsMonoidal

/-! # Pure tensors and unitors in the finite bimodule category -/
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

def pair (x : M.V) (y : N.V) : (M ⊗ N).V := (relativePair M N y).hom.hom x

theorem pair_map {M N M' N' : FiniteBimodule k R} (f : M ⟶ M') (g : N ⟶ N')
    (x : M.V) (y : N.V) :
    (f ⊗ₘ g).hom.hom.hom (pair M N x y) =
      pair M' N' (f.hom.hom.hom x) (g.hom.hom.hom y) :=
  congrArg (fun q : M.V ⟶ (M' ⊗ N').V => q.hom.hom x) (relativePair_tensorHom f g y)

abbrev run (M : FiniteBimodule k R) := ((tensorFunctor k R).obj M).obj

def point (x : M.V) : (L) ⟶ (run M).obj (L) :=
  element M.V x ≫ (coefficient M).hom.hom

theorem pair_eq (x : M.V) (y : N.V) :
    element _ (pair M N x y) = point M x ≫ (run M).map (point N y) := by
  rw [pair,← element_comp,relativePair_eq,tensorIncl_eq,point,point]
  change _ ≫ _ ≫ (run M).map _ ≫ (run M).map _ = _
  erw [← (run M).map_comp,assoc]
  rfl

theorem point_image (G : RightExactEnd k R) (x : G.obj.obj (L)) :
    point ((E).functor.obj G) x = element _ x ≫ ((E).unit.app G).hom.app (L) := by
  change element _ x ≫ ((E).counitInv.app ((E).functor.obj G)).hom = _
  rw [Equivalence.counitInv_app_functor]
  rfl

omit [IsNoetherianRing R] in
theorem element_one : element (L) (1 : R) = 𝟙 _ := by
  apply FGModuleCat.hom_ext
  exact LinearMap.ext_ring (mul_one (1 : R))

def baseOne : (J).V := (1 : R)

theorem left_pair (x : M.V) :
    (λ_ M).hom.hom.hom.hom (pair (J) M baseOne x) = x := by
  apply (element _).injective
  rw [← element_comp,pair_eq,assoc]
  let G : RightExactEnd k R := 𝟙_ _
  let α := ((E).unitIso.app G).hom.hom
  let β := ((E).unitIso.app G).inv.hom
  change point ((E).functor.obj G) (1 : R) ≫ _ ≫ _ = _
  rw [point_image]
  change (element (L) (1 : R) ≫ α.app (L)) ≫ (run (J)).map (point M x) ≫
    (β.app _ ≫ 𝟙 _) ≫ (coefficient M).inv.hom = _
  erw [element_one,id_comp,comp_id,β.naturality_assoc,← assoc]
  have t : α.app (L) ≫ β.app (L) = 𝟙 _ :=
    NatTrans.congr_app (congrArg (fun f : G ⟶ G => f.hom) ((E).unitIso.app G).hom_inv_id) _
  erw [t,id_comp,point,assoc]
  change element M.V x ≫ ((coefficient M).hom ≫ (coefficient M).inv).hom = _
  rw [Iso.hom_inv_id,FiniteBimodule.id_hom,comp_id]

theorem right_pair (x : M.V) :
    (ρ_ M).hom.hom.hom.hom (pair M (J) x baseOne) = x := by
  apply (element _).injective
  rw [← element_comp,pair_eq,assoc]
  let G : RightExactEnd k R := 𝟙_ _
  change _ ≫ (run M).map (point ((E).functor.obj G) (1 : R)) ≫ _ = _
  rw [point_image]
  change point M x ≫ (run M).map (element (L) (1 : R) ≫ ((E).unit.app G).hom.app (L)) ≫
    ((run M).map (((E).unitIso.app G).inv.hom.app (L)) ≫
      ((run M).map (𝟙 (L)) ≫ 𝟙 _) ≫ 𝟙 _) ≫ (coefficient M).inv.hom = _
  have t : ((E).unit.app G).hom.app (L) ≫ ((E).unitInv.app G).hom.app (L) = 𝟙 _ :=
    NatTrans.congr_app (congrArg (fun f : G ⟶ G => f.hom) ((E).unitIso.app G).hom_inv_id) _
  erw [element_one,id_comp,(run M).map_id,comp_id,← (run M).map_comp_assoc,t,(run M).map_id,
    id_comp,point,assoc]
  change element M.V x ≫ ((coefficient M).hom ≫ (coefficient M).inv).hom = _
  rw [Iso.hom_inv_id,FiniteBimodule.id_hom,comp_id]

end CatLib.FiniteEilenbergWatts
