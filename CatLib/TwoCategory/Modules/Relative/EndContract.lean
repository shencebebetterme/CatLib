/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:28:41 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.EndBalanceTensor
public import CatLib.TwoCategory.Modules.Relative.EndValue
public import CatLib.TensorCategory.Module.BalancedComposition

/-! # The contraction of two bimodule endomorphisms on generators

Evaluate the balanced contraction on a pure object, and then on
the two universal elements defining the free endofunctors.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] monoidalOppositeLeftAction endLeftAction endRightAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{max v u,v} k C D} {N : FiniteBimoduleCategory.{max v u,v} k D E}
    {P : FiniteBimoduleCategory.{max v u,v} k C E}
    (T : BimoduleTensorProduct.{v,max v u} k C D E M.carrier N.carrier P.carrier)

local notation "U" => mopFunctor M.endCat ⋙ M.toRightExact
local notation "V" => mopFunctor N.endCat ⋙ N.toRightExact
local notation "J" => endTensor T
local notation "B" => T.tensor.obj.toFunctor
local notation "S" => T.toRelativeDeligneTensorProduct
local notation "W" => T.tensor.obj
local notation "b" m:max n:max => (B).obj (m,n)
local notation "a" F:max G:max m:max n:max => (endTensorApp T F G m n).hom

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
variable {F F' : M.endCat} {G G' : N.endCat} {Z : Center D} (m : M.carrier) (n : N.carrier)
    (r : F ⟶ F' ⊙ᵣ Z) (s : Z ⊙ₗ G ⟶ G')

theorem endContract_app :
    (P.eval (b m n)).map ((endBalanced T).contract Z r s) ≫ a F' G' m n =
      a F G m n ≫ (W).contract Z.1
        ((M.eval m).map r ≫ (M.endRightIso m F' Z).hom) ((N.eval n).map s) := by
  change (P.eval (b m n)).map ((J).map (r ×ₘ 𝟙 G) ≫ (balancing T F' Z G).hom ≫
    (J).map (𝟙 F' ×ₘ s)) ≫ _ = _
  rw [(P.eval _).map_comp, (P.eval _).map_comp, assoc, assoc, endMap_pure,
    endBalance_pure_assoc, endMap_pure_assoc, (N.eval n).map_id, (M.eval m).map_id]
  rw [← (B).map_comp_assoc]
  simp only [prod_comp, comp_id]
  rfl

local notation "L" F:max => (M.endEmbedding.obj F).unmop.toFunctor
local notation "R" => ((S).middle m n).obj

def middleEndIso (F' : M.endCat) (G' : N.endCat) :
    (R) ⋙ P.underlying.obj ((J).obj (F',G')) ≅
      ((S).middle ((M.eval m).obj F') ((N.eval n).obj G')).obj :=
  NatIso.ofComponents (fun d => endTensorApp T F' G' (m ⊙ᵣ d) n ≪≫
    ((W).first ((N.eval n).obj G')).mapIso (μₗIso (L F') (mop d) m).symm) (by
    intro x y t
    change (P.underlying.obj ((J).obj (F',G'))).map ((B).map (m ⊴ᵣ t ×ₘ 𝟙 n)) ≫
      a F' G' (m ⊙ᵣ y) n ≫ _ = (_ ≫ _) ≫ _
    rw [endTensorApp_naturality_assoc, (N.underlying.obj G').map_id]
    change _ ≫ ((W).first ((N.eval n).obj G')).map ((L F').map (t.mop ⊵ₗ m)) ≫
        ((W).first _).map (δₗ (L F') (mop y) m) =
      (_ ≫ ((W).first _).map (δₗ (L F') (mop x) m)) ≫ ((W).first _).map _
    rw [assoc, ← Functor.map_comp, ← Functor.map_comp, δₗ_naturality_left]
    rfl)

theorem contractSandwich {x x' x'' t : M.carrier} {y y' y'' : N.carrier} (d : D)
    (f : x ⟶ x') (g : y ⟶ y') (i : x' ⟶ x'' ⊙ᵣ d) (j : d ⊙ₗ y' ⟶ y'') (c : x'' ⟶ t) :
    ((W).first y).map f ≫ ((W).second x').map g ≫ (W).contract d i j ≫ ((W).first y'').map c =
    (W).contract d (f ≫ i ≫ c ⊵ᵣ d) (d ⊴ₗ g ≫ j) := by
  let l := i ≫ c ⊵ᵣ d
  have w : ((W).second x').map g ≫ ((W).first y').map l =
      ((W).first y).map l ≫ ((W).second (t ⊙ᵣ d)).map g :=
    ((W).secondMap l).naturality g
  have v : ((W).second x'').map j ≫ ((W).first y'').map c =
      ((W).first (d ⊙ₗ y')).map c ≫ ((W).second t).map j :=
    ((W).secondMap c).naturality j
  change _ ≫ _ ≫ (((W).first y').map i ≫ _ ≫ ((W).second _).map j) ≫ _ =
    ((W).first y).map (f ≫ l) ≫ _ ≫ ((W).second t).map (_ ≫ _)
  rw [assoc, assoc, v]
  erw [(W).balance_first_assoc, ← ((W).first y').map_comp_assoc, reassoc_of% w,
    (W).balance_second_assoc, ((W).first y).map_comp f l, ((W).second t).map_comp, assoc]
  rfl

def freeRightValue (f : m ⟶ (M.eval m).obj F) :
    m ⟶ (M.eval m).obj F' ⊙ᵣ Z.1 :=
  f ≫ (M.eval m).map r ≫ (M.endRightIso m F' Z).hom

theorem freeRightValue_bijective {m : M.carrier} {f : m ⟶ (M.eval m).obj F}
    (h : IsFreeEnd F f) (F' : M.endCat) (Z : Center D) :
    Function.Bijective (fun r : F ⟶ F' ⊙ᵣ Z => freeRightValue m r f) := by
  let e := (Equiv.ofBijective _ (h.bijective (F' ⊙ᵣ Z))).trans
    ((Iso.refl _).homCongr (M.endRightIso m F' Z))
  have eq : (fun r : F ⟶ F' ⊙ᵣ Z => freeRightValue m r f) = e := by
    funext u
    change _ = 𝟙 _ ≫ (_ ≫ _) ≫ _
    rw [id_comp, assoc]
    rfl
  rw [eq]
  exact e.bijective

theorem freeRightValue_translate (f : m ⟶ (M.eval m).obj F) (d : D) :
    f ⊵ᵣ d ≫ μₗ (L F) (mop d) m ≫ (M.eval (m ⊙ᵣ d)).map r ≫
      (M.endRightIso (m ⊙ᵣ d) F' Z).hom ≫ δₗ (L F') (mop d) m ⊵ᵣ Z.1 =
    (freeRightValue m r f) ⊵ᵣ d ≫ (αᵣ ((M.eval m).obj F') Z.1 d).inv ≫
      ((M.eval m).obj F') ⊴ᵣ (Z.2.β d).hom ≫ (αᵣ ((M.eval m).obj F') d Z.1).hom := by
  let t := r ≫ ((M.centerRight.obj Z).2.β F').inv
  let X := (M.centerRight.obj Z).1 ⊗ F'
  have w : μₗ (L F) (mop d) m ≫ (M.eval (m ⊙ᵣ d)).map t =
      (M.eval m).map t ⊵ᵣ d ≫ μₗ (L X) (mop d) m :=
    (M.endEmbedding.map t).unmop.right (mop d) m
  have h (x : M.carrier) :
      (M.eval x).map r ≫ (M.endRightIso x F' Z).hom = (M.eval x).map t :=
    ((M.eval x).map_comp _ _).symm
  rw [← assoc _ (M.endRightIso (m ⊙ᵣ d) F' Z).hom, h, reassoc_of% w, freeRightValue, h,
    MonoidalRightAction.comp_actionHomLeft, assoc]
  let y := (M.eval m).obj F'
  let Q := (M.centerRight.obj Z).1
  change _ ≫ _ ≫ ((((𝟙 _ ≫ μₗ (L Q) (mop d) y) ≫ 𝟙 _) ≫
    (μₗ (L F') (mop d) m) ⊵ᵣ Z.1) ≫ 𝟙 _) ≫ _ = _
  erw [id_comp, comp_id, comp_id, assoc _ _ (δₗ (L F') (mop d) m ⊵ᵣ Z.1),
    ← MonoidalRightAction.comp_actionHomLeft, μₗ_comp_δₗ, MonoidalRightAction.id_actionHomLeft, comp_id]
  change _ ≫ _ ≫ (((αᵣ y Z.1 d).inv ≫ y ⊴ᵣ (Z.2.β d).hom) ≫ (αᵣ y d Z.1).hom) = _
  rw [assoc]

end CatLib.FiniteBimoduleCategory
