/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:09:22 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndFamily
public import CatLib.TwoCategory.Modules.Relative.FreeRowsLeft
public import CatLib.TwoCategory.Modules.Relative.FreeRowsBalance

/-! # Restricting and extending balanced endomorphism families

An equivariant family restricts to its values along the universal
element in the second variable. When that element is free, extension
along the second variable is inverse to this restriction.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction ModuleFunctor.toRightLinear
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

local notation "A" x:max y:max => (B).toFunctor.obj (x,y)
local notation "B₀" => (B).precompose (M.endEmbedding.obj F).unmop.asRight.toFunctor (W)

theorem EndFamily.balance_iff
    (r : ∀ x y, A ((U).obj x) ((W).obj y) ⟶ (V).obj (A x y))
    (x : M.carrier) (d : D) (y : N.carrier) :
    ((B₀).balance x d y).hom ≫ r x (d ⊙ₗ y) = r (x ⊙ᵣ d) y ≫ (V).map ((B).balance x d y).hom ↔
    ((B).first ((W).obj y)).map (μₗ (U) (mop d) x) ≫ r (x ⊙ᵣ d) y ≫ (V).map ((B).balance x d y).hom =
    ((B).balance ((U).obj x) d ((W).obj y)).hom ≫ ((B).second ((U).obj x)).map (μₗ (W) d y) ≫
      r x (d ⊙ₗ y) := by
  change (((B).first ((W).obj y)).map (δₗ (U) (mop d) x) ≫ _ ≫ _) ≫ _ = _ ↔ _
  erw [← cancel_epi (((B).first ((W).obj y)).map (μₗ (U) (mop d) x)), Category.assoc,
    Category.assoc _ (((B).second ((U).obj x)).map (μₗ (W) d y)),
    ← ((B).first _).map_comp_assoc, μₗ_comp_δₗ, CategoryTheory.Functor.map_id, Category.id_comp]
  exact eq_comm

variable {T ρ}

def FreeRows.family (r : FreeRows T ρ g) (h : IsFreeEnd G g) (l : IsLeftSliceMap T ρ) :
    EndFamily T F G H := by
  let a (x : M.carrier) (y : N.carrier) := (r.row x).hom.app y
  refine ⟨⟨⟨fun p => a p.1 p.2, ?_⟩, ?_⟩, r.left h l, ?_⟩
  · rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨u,v⟩
    have q : ((B).second ((U).obj x')).map ((W).map v) ≫ a x' y' =
        a x' y ≫ (V).map (((B).second x').map v) := (r.row x').hom.naturality v
    have fac {i i' : M.carrier} {j j' : N.carrier} (f : i ⟶ i') (g : j ⟶ j') :
        (B).toFunctor.map (f ×ₘ g) = ((B).first j).map f ≫ ((B).second i').map g := by
      change _ = (B).toFunctor.map (f ×ₘ 𝟙 j) ≫ (B).toFunctor.map (𝟙 i' ×ₘ g)
      simp [← CategoryTheory.Functor.map_comp]
    change (B).toFunctor.map ((U).map u ×ₘ (W).map v) ≫ a x' y' = a x y ≫ (V).map ((B).toFunctor.map (u ×ₘ v))
    rw [fac, fac, Category.assoc, q, (V).map_comp]
    erw [← Category.assoc, r.naturality h, Category.assoc]
  · intro x d y
    exact (EndFamily.balance_iff (T := T) (F := F) (G := G) (H := H) a x d y).mpr (r.balance h x d y)
  · intro Y x y
    rw [← Category.assoc]
    exact (r.row x).comm (mop Y) y

namespace EndFamily
variable (a : EndFamily T F G H)

theorem natural_first {x x' : M.carrier} (u : x ⟶ x') (y : N.carrier) :
    ((B).first ((W).obj y)).map ((U).map u) ≫ a.app x' y =
      a.app x y ≫ (V).map (((B).first y).map u) := by
  have q := a.hom.hom.naturality (u ×ₘ 𝟙 y)
  change (B).toFunctor.map ((U).map u ×ₘ (W).map (𝟙 y)) ≫ a.app x' y = _ at q
  rw [(W).map_id] at q
  exact q

theorem natural_second (x : M.carrier) {y y' : N.carrier} (v : y ⟶ y') :
    ((B).second ((U).obj x)).map ((W).map v) ≫ a.app x y' =
      a.app x y ≫ (V).map (((B).second x).map v) := by
  have q := a.hom.hom.naturality (𝟙 x ×ₘ v)
  change (B).toFunctor.map ((U).map (𝟙 x) ×ₘ (W).map v) ≫ a.app x y' = _ at q
  rw [(U).map_id] at q
  exact q

def slice (g : n ⟶ (N.eval n).obj G) :
    (U) ⋙ (B).first n ⟶ (B).first n ⋙ (V) where
  app x := ((B).second ((U).obj x)).map g ≫ a.app x n
  naturality {x x'} p := by
    have w : ((B).second ((U).obj x)).map g ≫ ((B).first ((W).obj n)).map ((U).map p) =
        ((B).first n).map ((U).map p) ≫ ((B).second ((U).obj x')).map g :=
      ((B).secondMap ((U).map p)).naturality g
    change ((B).first n).map ((U).map p) ≫ _ ≫ _ = (_ ≫ _) ≫ (V).map (((B).first n).map p)
    erw [← Category.assoc, ← w, Category.assoc, a.natural_first, Category.assoc]

theorem left_slice (g : n ⟶ (N.eval n).obj G) : IsLeftSliceMap T (a.slice g) := by
  intro X x
  have w : ((B).second (X ⊙ₗ (U).obj x)).map g ≫ ((B).first ((W).obj n)).map (μₗ (U) X x) =
      ((B).first n).map (μₗ (U) X x) ≫ ((B).second ((U).obj (X ⊙ₗ x))).map g :=
    ((B).secondMap (μₗ (U) X x)).naturality g
  apply (cancel_epi (T.outer.leftIso X ((U).obj x) n).hom).mp
  simp only [Iso.hom_inv_id_assoc, slice, actionHomRight_comp, Category.assoc]
  erw [← reassoc_of% w, ← Category.assoc, ← T.outer.left_naturality, Category.assoc,
    reassoc_of% a.left, ← (V).map_comp_assoc, Iso.hom_inv_id, (V).map_id,
    Category.id_comp, μₗ_comp_δₗ, Category.comp_id]

def right_rows (g : n ⟶ (N.eval n).obj G) : FreeRows T (a.slice g) g where
  row x := ⟨⟨fun y => a.app x y, fun _ _ f => a.natural_second x f⟩,
    fun Y y => (Category.assoc _ _ _).trans (a.right Y.unmop x y)⟩
  value x d := by
    apply (cancel_epi ((B).balance ((U).obj x) d n).hom).mp
    have w : ((B).second ((U).obj x ⊙ᵣ d)).map g ≫
        ((B).first ((W).obj n)).map (μₗ (U) (mop d) x) =
        ((B).first n).map (μₗ (U) (mop d) x) ≫ ((B).second ((U).obj (x ⊙ᵣ d))).map g :=
      ((B).secondMap (μₗ (U) (mop d) x)).naturality g
    have v := (balance_iff (T := T) (F := F) (G := G) (H := H) a.app x d n).mp
      (a.hom.comm x d n)
    erw [rightSeed_balanced, ((B).second ((U).obj x)).map_comp, Category.assoc,
      ← Category.assoc, ← (B).balance_second, Category.assoc, ← v, reassoc_of% w,
      Category.assoc]
    rfl

theorem ext_of_slice {a b : EndFamily T F G H} (h : IsFreeEnd G g)
    (e : a.slice g = b.slice g) (x : M.carrier) (y : N.carrier) :
    a.app x y = b.app x y := by
  suffices (a.right_rows g).row x = (b.right_rows g).row x from congrArg (fun t => t.hom.app y) this
  refine h.rightMap_ext (K ((U).obj x)) ((K x).comp (J)) (T.tensor.property.2 _)
    (rightExactLinear_comp k P.carrier (T.tensor.property.2 _) (P.underlying_rightExact H))
      _ _ (fun d => ((a.right_rows g).value x d).trans ?_)
  rw [e]
  exact ((b.right_rows g).value x d).symm

end EndFamily
end CatLib.FiniteBimoduleCategory
