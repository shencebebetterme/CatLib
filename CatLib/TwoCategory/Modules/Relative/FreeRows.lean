/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:00:58 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.RightSlices
public import CatLib.TwoCategory.Modules.Relative.MiddleFamily

/-! # Extending one row of a balanced transformation

The right module transformations indexed by the first input are
natural because one can test their equality on the translates of the
second generator.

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

theorem rightSeed_naturality {x x' : M.carrier} (a : x ⟶ x') (d : D) :
    ((B).first (d ⊙ₗ n)).map ((U).map a) ≫ (rightSeed T ρ x').app d =
      (rightSeed T ρ x).app d ≫ (V).map (((B).first (d ⊙ₗ n)).map a) := by
  have s {m m' : M.carrier} (p : m ⟶ m') :
      ((B).balance m d n).hom ≫ ((B).first (d ⊙ₗ n)).map p =
        ((B).first n).map (p ⊵ᵣ d) ≫ ((B).balance m' d n).hom := (B).balance_first p d n
  have u : ((U).map a) ⊵ᵣ d ≫ μₗ (U) (mop d) x' =
      μₗ (U) (mop d) x ≫ (U).map (a ⊵ᵣ d) := μₗ_naturality_right (U) (mop d) a
  have v : ((B).first n).map ((U).map (a ⊵ᵣ d)) ≫ ρ.app (x' ⊙ᵣ d) =
      ρ.app (x ⊙ᵣ d) ≫ (V).map (((B).first n).map (a ⊵ᵣ d)) := ρ.naturality _
  apply (cancel_epi ((B).balance ((U).obj x) d n).hom).mp
  erw [reassoc_of% (s ((U).map a)), rightSeed_balanced, ← Category.assoc _ ((rightSeed T ρ x).app d),
    rightSeed_balanced, ← ((B).first n).map_comp_assoc, u,
    ((B).first n).map_comp, Category.assoc, reassoc_of% v]
  simp only [Category.assoc, ← (V).map_comp, s]
  rfl

/-- A family of right module transformations satisfying the prescribed
values on the left translates of the second generator. -/
structure FreeRows (g : n ⟶ (N.eval n).obj G) where
  row (x : M.carrier) : (Z).comp (K ((U).obj x)) ⟶ (K x).comp (J)
  value (x : M.carrier) (d : D) :
    ((B).second ((U).obj x)).map (d ⊴ₗ g ≫ μₗ (W) d n) ≫
      (row x).hom.app (d ⊙ₗ n) = (rightSeed T ρ x).app d

theorem IsFreeEnd.exists_rows (h : IsFreeEnd G g) : Nonempty (FreeRows T ρ g) := by
  choose θ a using fun x => (h.existsUnique_second T ρ x).exists
  refine ⟨⟨fun x => ⟨θ x, ?_⟩, fun x => (a x).2⟩⟩
  exact (ModuleFunctor.comp_comm_iff (Z) (K ((U).obj x)) ((K x).comp (J)) (θ x)).mpr
    (fun Y => (a x).1 Y.unmop)

namespace FreeRows
variable {T ρ} (r : FreeRows T ρ g)

theorem recover (x : M.carrier) :
    ((B).second ((U).obj x)).map g ≫ (r.row x).hom.app n = ρ.app x :=
  rightSeed_recover T ρ x (r.row x).hom (r.value x)

theorem naturality (h : IsFreeEnd G g) {x x' : M.carrier} (a : x ⟶ x') (y : N.carrier) :
    ((B).first ((W).obj y)).map ((U).map a) ≫ (r.row x').hom.app y =
      (r.row x).hom.app y ≫ (V).map (((B).first y).map a) := by
  let l := ModuleFunctor.whiskerLeft (Z) (rightSliceMap T ((U).map a)) ≫ r.row x'
  let j := r.row x ≫ ModuleFunctor.whiskerRight (rightSliceMap T a) (J)
  suffices l = j from congrArg (fun t => t.hom.app y) this
  refine h.rightMap_ext (K ((U).obj x)) ((K x').comp (J)) (T.tensor.property.2 _)
    (rightExactLinear_comp k P.carrier (T.tensor.property.2 _) (P.underlying_rightExact H)) l j ?_
  intro d
  let p := d ⊴ₗ g ≫ μₗ (W) d n
  have comm : ((B).second ((U).obj x)).map p ≫ ((B).first ((W).obj (d ⊙ₗ n))).map ((U).map a) =
      ((B).first (d ⊙ₗ n)).map ((U).map a) ≫ ((B).second ((U).obj x')).map p :=
    ((B).secondMap ((U).map a)).naturality p
  change ((B).second ((U).obj x)).map p ≫ ((B).first ((W).obj (d ⊙ₗ n))).map ((U).map a) ≫
      (r.row x').hom.app (d ⊙ₗ n) =
    ((B).second ((U).obj x)).map p ≫ (r.row x).hom.app (d ⊙ₗ n) ≫ (V).map (((B).first (d ⊙ₗ n)).map a)
  erw [← Category.assoc,comm,Category.assoc]
  erw [r.value x' d, ← Category.assoc _ ((r.row x).hom.app (d ⊙ₗ n)), r.value x d]
  exact rightSeed_naturality T ρ a d

end FreeRows
end CatLib.FiniteBimoduleCategory
