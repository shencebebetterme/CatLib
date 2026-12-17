/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:51:11 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Transport
public import CatLib.TwoCategory.Modules.Relative.BalancedSquare

/-! # Tensoring pointwise comparisons of bimodule functors

On two exterior factors transport commutes with the two actions and the
middle balancing. This permits pasting squares on iterated products.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M M' : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N N' : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    (F : M ⟶ M') (G : N ⟶ N')
    {m p : M.carrier} {m' p' : M'.carrier} {n q : N.carrier} {n' q' : N'.carrier}

local notation "T" => M.relativeTensor N
local notation "S" => M'.relativeTensor N'
local notation "B" => (T).tensor.obj
local notation "B'" => (S).tensor.obj

/-- Tensor the two isomorphisms specifying the images of the chosen points. -/
def tensorPoint (a : F.obj.toFunctor.obj m ≅ m') (c : G.obj.toFunctor.obj n ≅ n') :
    (tensorMap (T) (S) F G).obj.toFunctor.obj ((B).toFunctor.obj (m,n)) ≅
      (B').toFunctor.obj (m',n') :=
  (tensorMapSquare (T) (S) F G).app m n ≪≫ (B').toFunctor.mapIso (a.prod c)

variable {F G} {a : F.obj.toFunctor.obj m ≅ m'} {b : F.obj.toFunctor.obj p ≅ p'}
    {c : G.obj.toFunctor.obj n ≅ n'} {d : G.obj.toFunctor.obj q ≅ q'}

local notation "J" => tensorMap (T) (S) F G
local notation "e" => tensorMapSquare (T) (S) F G
local notation "R" => (B').toFunctor

theorem Transports.pair {f : m ⟶ p} {f' : m' ⟶ p'} {g : n ⟶ q} {g' : n' ⟶ q'}
    (l : Transports F a b f f') (r : Transports G c d g g') :
    Transports (J) (tensorPoint F G a c) (tensorPoint F G b d)
      ((B).toFunctor.map (f ×ₘ g)) ((R).map (f' ×ₘ g')) := by
  unfold Transports
  change _ ≫ ((e).app p q).hom ≫ (R).map (b.hom ×ₘ d.hom) =
    (((e).app m n).hom ≫ (R).map (a.hom ×ₘ c.hom)) ≫ _
  rw [reassoc_of% (e).naturality, Category.assoc, ← (R).map_comp, ← (R).map_comp]
  exact congrArg (_ ≫ ·) (congrArg (R).map (Prod.ext l r))

theorem TransportsAction.pairLeft {X : C} {f : X ⊙ₗ m ⟶ p} {f' : X ⊙ₗ m' ⟶ p'}
    (l : TransportsAction F X a b f f') (c : G.obj.toFunctor.obj n ≅ n') :
    TransportsAction (J) X (tensorPoint F G a c) (tensorPoint F G b c)
      (((T).outer.leftIso X m n).hom ≫ ((B).first n).map f)
      (((S).outer.leftIso X m' n').hom ≫ ((B').first n').map f') := by
  unfold TransportsAction
  change _ ≫ _ ≫ ((e).app p n).hom ≫ (R).map (b.hom ×ₘ c.hom) =
    X ⊴ₗ (((e).app m n).hom ≫ (R).map (a.hom ×ₘ c.hom)) ≫ _ ≫ (R).map (f' ×ₘ 𝟙 n')
  erw [Functor.map_comp, Category.assoc, reassoc_of% (e).naturality f (𝟙 n),
    reassoc_of% (e).left, G.obj.toFunctor.map_id, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, (S).outer.left_map_assoc, ← (R).map_comp, ← (R).map_comp, ← (R).map_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (R).map (Prod.ext ?_ ?_)))
  · exact l
  · simp

theorem TransportsAction.pairRight {Y : E} {g : n ⊙ᵣ Y ⟶ q} {g' : n' ⊙ᵣ Y ⟶ q'}
    (a : F.obj.toFunctor.obj m ≅ m') (r : TransportsAction G (mop Y) c d g g') :
    TransportsAction (J) (mop Y) (tensorPoint F G a c) (tensorPoint F G a d)
      (((T).outer.rightIso m n Y).hom ≫ ((B).second m).map g)
      (((S).outer.rightIso m' n' Y).hom ≫ ((B').second m').map g') := by
  unfold TransportsAction
  change _ ≫ _ ≫ ((e).app m q).hom ≫ (R).map (a.hom ×ₘ d.hom) =
    (((e).app m n).hom ≫ (R).map (a.hom ×ₘ c.hom)) ⊵ᵣ Y ≫ _ ≫ (R).map (𝟙 m' ×ₘ g')
  erw [Functor.map_comp, Category.assoc, reassoc_of% (e).naturality (𝟙 m) g,
    reassoc_of% (e).right, F.obj.toFunctor.map_id, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, (S).outer.right_map_assoc, ← (R).map_comp, ← (R).map_comp, ← (R).map_comp]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (R).map (Prod.ext ?_ ?_)))
  · simp
  · exact r

/-- The middle balancing, including arbitrary reindexing isomorphisms
on either side, is transported to the corresponding balancing. -/
theorem Transports.balance {z : D} {f : m ⊙ᵣ z ≅ p} {f' : m' ⊙ᵣ z ≅ p'}
    {g : z ⊙ₗ n ≅ q} {g' : z ⊙ₗ n' ≅ q'}
    (l : TransportsAction F (mop z) a b f.hom f'.hom)
    (r : TransportsAction G z c d g.hom g'.hom) :
    Transports (J) (tensorPoint F G b c) (tensorPoint F G a d)
      ((B).contract z f.inv g.hom) ((B').contract z f'.inv g'.hom) := by
  have hl : (F.obj.toFunctor.map f.inv ≫ δₗ F.obj.toFunctor (mop z) m) ≫ a.hom ⊵ᵣ z =
      b.hom ≫ f'.inv := by
    apply (cancel_mono f'.hom).mp
    unfold TransportsAction at l
    erw [Category.assoc, Category.assoc, ← l, δₗ_comp_μₗ_assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id]
    simp
  let i := (e).exteriorIso (TensorSquare.tensorMap_balanced (T) (S) F G)
  have w := BalancedBifunctor.comparison_contract (J).obj.toFunctor i z f.inv g.hom
  rw [BalancedBifunctor.precompose_contract] at w
  unfold Transports
  change _ ≫ i.hom.hom.app (m,q) ≫ (R).map (a.hom ×ₘ d.hom) =
    (i.hom.hom.app (p,n) ≫ (R).map (b.hom ×ₘ c.hom)) ≫ _
  rw [reassoc_of% w, Category.assoc, BalancedBifunctor.contract_map, BalancedBifunctor.map_contract]
  unfold TransportsAction at r
  erw [hl, Category.assoc, r]

end CatLib.FiniteSemisimpleBimoduleCategory
