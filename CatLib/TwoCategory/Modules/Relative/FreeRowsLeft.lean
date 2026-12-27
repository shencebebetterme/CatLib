/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:02:51 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.FreeRows
public import CatLib.TensorCategory.Module.BalancedSliceShift

/-! # Left linearity of the extended rows

The seed is the composite of the slice balancing and the interchange
maps of the first module functor. Test the two proposed maps of right
modules on the left translates of the second generator.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe v u

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{max v u,v} k C D} {N : FiniteBimoduleCategory.{max v u,v} k D E}
    {P : FiniteBimoduleCategory.{max v u,v} k C E}
    (T : BimoduleTensorProduct.{v,max v u} k C D E M.carrier N.carrier P.carrier)
    {n : N.carrier} {F : M.endCat} {H : P.endCat} {G : N.endCat} {g : n ⟶ (N.eval n).obj G}
    (ρ : (M.endEmbedding.obj F).unmop.toFunctor ⋙ T.tensor.obj.first n ⟶
      T.tensor.obj.first n ⋙ (P.endEmbedding.obj H).unmop.toFunctor)

local notation "B" => T.tensor.obj
local notation "U" => (M.endEmbedding.obj F).unmop.toFunctor
local notation "V" => (P.endEmbedding.obj H).unmop.toFunctor
local notation "W" => (N.endEmbedding.obj G).unmop.toFunctor
local notation "J" => (P.endEmbedding.obj H).unmop.asRight
local notation "Z" => (N.endEmbedding.obj G).unmop.asRight
local notation "K" => T.outer.rightSlice

open ModuleFunctor
local notation "X₁" => (M.endEmbedding.obj F).unmop.toModuleFunctor
local notation "X₂" => (P.endEmbedding.obj H).unmop.toModuleFunctor

/-- The left equivariance of a transformation of the first slice. -/
def IsLeftSliceMap : Prop :=
  ∀ (X : C) (x : M.carrier), (T.outer.leftIso X ((U).obj x) n).inv ≫
    X ⊴ₗ ρ.app x = ((B).first n).map (μₗ (U) X x) ≫
      ρ.app (X ⊙ₗ x) ≫ (V).map (T.outer.leftIso X x n).inv ≫
        δₗ (V) X ((B).toFunctor.obj (x,n))

variable {T ρ}

theorem IsLeftSliceMap.seed (l : IsLeftSliceMap T ρ) (X : C) (x : M.carrier) (d : D) :
    (T.outer.leftIso X ((U).obj x) (d ⊙ₗ n)).hom ≫
      ((B).first (d ⊙ₗ n)).map (μₗ (U) X x) ≫ (rightSeed T ρ (X ⊙ₗ x)).app d =
    X ⊴ₗ (rightSeed T ρ x).app d ≫ μₗ (V) X ((B).toFunctor.obj (x,d ⊙ₗ n)) ≫
      (V).map (T.outer.leftIso X x (d ⊙ₗ n)).hom := by
  let R := M.bimodule.rightTranslations.obj d
  let L := T.outer.leftSlice n
  let y := T.outer.sliceBalance d n
  let a : (X₁).comp L ⟶ L.comp (X₂) :=
    ⟨ρ, (comp_comm_iff (X₁) L (L.comp (X₂)) ρ).mpr l⟩
  let c : (X₁).comp R ⟶ R.comp (X₁) :=
    (BimoduleFunctor.relativeCrossingIso C D M.carrier (M.endEmbedding.obj F).unmop (mop d)).unmop.inv
  let b : (X₁).comp (T.outer.leftSlice (d ⊙ₗ n)) ⟶
      (T.outer.leftSlice (d ⊙ₗ n)).comp (X₂) :=
    ModuleFunctor.whiskerLeft (X₁) y.inv ≫
    (ModuleFunctor.associator (X₁) R L).inv ≫
    ModuleFunctor.whiskerRight c L ≫
    (ModuleFunctor.associator R (X₁) L).hom ≫ ModuleFunctor.whiskerLeft R a ≫
    (ModuleFunctor.associator R L (X₂)).inv ≫ ModuleFunctor.whiskerRight y.hom (X₂)
  have e (z : M.carrier) : b.hom.app z = (rightSeed T ρ z).app d := by
    change _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Category.id_comp, Category.id_comp]
    rfl
  rw [← e, ← e, ← Category.assoc]
  exact b.comm X x

namespace FreeRows

variable (r : FreeRows T ρ g)

theorem left (h : IsFreeEnd G g) (l : IsLeftSliceMap T ρ) (X : C) (x : M.carrier)
    (y : N.carrier) :
    (T.outer.leftIso X ((U).obj x) ((W).obj y)).hom ≫
      ((B).first ((W).obj y)).map (μₗ (U) X x) ≫ (r.row (X ⊙ₗ x)).hom.app y =
    X ⊴ₗ (r.row x).hom.app y ≫ μₗ (V) X ((B).toFunctor.obj (x,y)) ≫
      (V).map (T.outer.leftIso X x y).hom := by
  let L := P.translateLeft X
  let R := (K ((U).obj x)).comp L
  let S := (K (X ⊙ₗ x)).comp (J)
  let a : (Z).comp R ⟶ S :=
    ModuleFunctor.whiskerLeft (Z) (rightSliceLeft T ((U).obj x) X ≫ rightSliceMap T (μₗ (U) X x)) ≫
      r.row (X ⊙ₗ x)
  let b : (Z).comp R ⟶ S :=
    (ModuleFunctor.associator (Z) _ L).inv ≫ ModuleFunctor.whiskerRight (r.row x) L ≫
    (ModuleFunctor.associator (K x) (J) L).hom ≫
    ModuleFunctor.whiskerLeft (K x) (rightLinearLineator (P.endEmbedding.obj H).unmop X) ≫
    (ModuleFunctor.associator (K x) L (J)).inv ≫ ModuleFunctor.whiskerRight (rightSliceLeft T x X) (J)
  have av (z : N.carrier) : a.hom.app z =
      (T.outer.leftIso X ((U).obj x) ((W).obj z)).hom ≫
        ((B).first ((W).obj z)).map (μₗ (U) X x) ≫ (r.row (X ⊙ₗ x)).hom.app z := Category.assoc _ _ _
  have bv (z : N.carrier) : b.hom.app z =
      X ⊴ₗ (r.row x).hom.app z ≫ μₗ (V) X ((B).toFunctor.obj (x,z)) ≫
        (V).map (T.outer.leftIso X x z).hom := by
    change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Category.id_comp, Category.id_comp]
    rfl
  suffices a = b by rw [← av, ← bv, this]
  refine h.rightMap_ext R S (rightExactLinear_comp k P.carrier (T.tensor.property.2 _) (P.leftBy X))
    (rightExactLinear_comp k P.carrier (T.tensor.property.2 _) (P.underlying_rightExact H)) a b ?_
  intro d
  let p := d ⊴ₗ g ≫ μₗ (W) d n
  change X ⊴ₗ ((B).second ((U).obj x)).map p ≫ _ =
    X ⊴ₗ ((B).second ((U).obj x)).map p ≫ _
  have w : ((B).second (X ⊙ₗ (U).obj x)).map p ≫ ((B).first ((W).obj (d ⊙ₗ n))).map (μₗ (U) X x) =
      ((B).first (d ⊙ₗ n)).map (μₗ (U) X x) ≫ ((B).second ((U).obj (X ⊙ₗ x))).map p :=
    ((B).secondMap (μₗ (U) X x)).naturality p
  erw [av, bv, ← Category.assoc, T.outer.left_naturality, Category.assoc, ← Category.assoc _ _ ((r.row _).hom.app _),
    w, Category.assoc, r.value, ← actionHomRight_comp_assoc, r.value, l.seed]

end FreeRows
end CatLib.FiniteBimoduleCategory
