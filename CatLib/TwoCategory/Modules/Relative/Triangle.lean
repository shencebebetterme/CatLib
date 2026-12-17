/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:55:10 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.TransportUnitor
public import CatLib.TwoCategory.Modules.Relative.TransportAssociator
public import CatLib.TwoCategory.Modules.Relative.TransportTensor
public import CatLib.TwoCategory.Modules.Relative.TripleDensity

/-! # The triangle comparison for the relative Deligne product

The two ways of removing a regular middle factor give the same functor
up to an invertible bimodule transformation. On a pure triple its component
is the balancing of the remaining product, conjugated by the canonical
point comparisons. Density makes this specification unique.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option quotPrecheck false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D E : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)

local notation "I" => regular k D
local notation "T" => M.relativeTensor N
local notation "U" => M.relativeTensor (I)
local notation "V" => (M.relativeProduct (I)).relativeTensor N
local notation "W" => (I).relativeTensor N
local notation "S" => M.relativeTensor ((I).relativeProduct N)
local notation "B" => (T).tensor.obj
local notation "u₀" => (U).tensor.obj
local notation "v₀" => (V).tensor.obj
local notation "w₀" => (W).tensor.obj
local notation "s₀" => (S).tensor.obj
local notation "X" => (M.relativeProduct (I)).relativeProduct N
local notation "Y" => (M.relativeProduct N)
local notation "A" => (M.relativeAssociator (I) N).hom
local notation "L" => N.relativeLeftUnitor.hom
local notation "R" => M.relativeRightUnitor.hom
local notation "K" => tensorMap (S) (T) (𝟙 M) (L)
local notation "mn" m:max d:max => M.exterior (I) m d
local notation "np" d:max n:max => (I).exterior N d n
local notation "x" m:max d:max n:max => (M.relativeProduct (I)).exterior N (mn m d) n
local notation "β" m:max d:max n:max => (B).balance m d n

/-- First remove the regular right factor of `M ⊠ D`. -/
abbrev triangleShort : X ⟶ Y := tensorMap (V) (T) (R) (𝟙 N)

/-- Reassociate, then remove the regular left factor of `D ⊠ N`. -/
abbrev triangleLong : X ⟶ Y := (A) ≫ (K)

local notation "F" => M.triangleShort N
local notation "G" => M.triangleLong N

/-- The short route lands at `(m · d) ⊠ n`. -/
def triangleShortPoint (m : M.carrier) (d : D) (n : N.carrier) :
    (F).obj.toFunctor.obj (x m d n) ≅ M.exterior N (m ⊙ᵣ d) n :=
  tensorPoint (R) (𝟙 N) (M.relativeRightUnitor_pure m d) (Iso.refl n)

/-- The long route lands at `m ⊠ (d · n)`. -/
def triangleLongPoint (m : M.carrier) (d : D) (n : N.carrier) :
    (G).obj.toFunctor.obj (x m d n) ≅ M.exterior N m (d ⊙ₗ n) :=
  compPoint (A) (K) (M.relativeAssociator_pure (I) N m d n)
    (tensorPoint (𝟙 M) (L) (Iso.refl m) (N.relativeLeftUnitor_pure d n))

local notation "a" m:max d:max n:max => M.triangleShortPoint N m d n
local notation "b" m:max d:max n:max => M.triangleLongPoint N m d n

/-- The triangle is the balancing, in the two presentations of pure tensors. -/
def trianglePoint (m : M.carrier) (d : D) (n : N.carrier) :
    (F).obj.toFunctor.obj (x m d n) ≅ (G).obj.toFunctor.obj (x m d n) :=
  ((a m d n) ≪≫ (β m d n)) ≪≫ (b m d n).symm

local notation "e" m:max d:max n:max => (M.trianglePoint N m d n).hom

namespace Triangle

theorem natural {m m' : M.carrier} {d d' : D} {n n' : N.carrier}
    (f : m ⟶ m') (g : d ⟶ d') (h : n ⟶ n') :
    (F).obj.toFunctor.map ((v₀).toFunctor.map ((u₀).toFunctor.map (f ×ₘ g) ×ₘ h)) ≫ e m' d' n' =
      e m d n ≫ (G).obj.toFunctor.map ((v₀).toFunctor.map ((u₀).toFunctor.map (f ×ₘ g) ×ₘ h)) := by
  have l := (Transports.rightUnitor M f g).pair (Transports.id (M := N) h)
  have r := (Transports.assoc M (I) N f g h).trans
    ((Transports.id (M := M) f).pair (Transports.leftUnitor N g h))
  exact (l.post _ _ ((B).naturality f g h)).compare r

theorem balance₁ (m : M.carrier) (y d : D) (n : N.carrier) :
    let f := ((v₀).first n).map ((u₀).balance m y d).hom
    (F).obj.toFunctor.map f ≫ e m (y ⊗ d) n =
      e (m ⊙ᵣ y) d n ≫ (G).obj.toFunctor.map f := by
  have l := (Transports.rightUnitorBalance M m y d).pair (Transports.id (M := N) (𝟙 n))
  have w := Transports.balance (f := Iso.refl _) (f' := Iso.refl _)
    (g := (W).outer.leftIso y d n) (g' := (αₗ y d n).symm)
    (TransportsAction.idRight M y (𝟙 (m ⊙ᵣ y))) (TransportsAction.leftUnitorLeft N y d n)
  unfold BalancedBifunctor.contract at w
  simp only [Iso.refl_inv, Iso.symm_hom, ← prod_id] at w
  erw [(s₀).toFunctor.map_id _, (B).toFunctor.map_id _, Category.id_comp, Category.id_comp] at w
  have r := (Transports.assocBalance₁Core M (I) N y m d n).trans w
  refine (l.post (β (m ⊙ᵣ y) d n) (β m (y ⊗ d) n) ?_).compare r
  rw [← Category.assoc (β (m ⊙ᵣ y) d n).hom, (B).balance_tensor]
  change _ = (_ ≫ _ ≫ ((B).second m).map (αₗ y d n).hom) ≫ ((B).second m).map (αₗ y d n).inv
  erw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

theorem balance₂ (m : M.carrier) (d y : D) (n : N.carrier) :
    let f := ((v₀).first n).map ((U).outer.rightIso m d y).inv ≫ ((v₀).balance (mn m d) y n).hom
    (F).obj.toFunctor.map f ≫ e m d (y ⊙ₗ n) =
      e m (d ⊗ y) n ≫ (G).obj.toFunctor.map f := by
  have l := Transports.balance (f := (U).outer.rightIso m d y) (f' := (αᵣ m d y).symm)
    (g := Iso.refl _) (g' := Iso.refl _)
    (TransportsAction.rightUnitorRight M m d y) (TransportsAction.idLeft N y (𝟙 (y ⊙ₗ n)))
  unfold BalancedBifunctor.contract at l
  simp only [Iso.refl_hom, Iso.symm_inv, ← prod_id] at l
  erw [(v₀).toFunctor.map_id _, (B).toFunctor.map_id _, Category.comp_id, Category.comp_id] at l
  have r := (Transports.assocBalance₂Core M (I) N y m d n).trans
    ((Transports.id (M := M) (𝟙 m)).pair (Transports.leftUnitorBalance N d y n))
  refine (l.post (β m (d ⊗ y) n) (β m d (y ⊙ₗ n)) ?_).compare r
  rw [Category.assoc]
  exact (B).associativity m d y n

theorem left (z : C) (m : M.carrier) (d : D) (n : N.carrier) :
    let f := ((V).outer.leftIso z (mn m d) n).hom ≫
      ((v₀).first n).map ((U).outer.leftIso z m d).hom
    μₗ (F).obj.toFunctor z (x m d n) ≫ (F).obj.toFunctor.map f ≫ e (z ⊙ₗ m) d n =
      z ⊴ₗ e m d n ≫ μₗ (G).obj.toFunctor z (x m d n) ≫ (G).obj.toFunctor.map f := by
  have l := (TransportsAction.rightUnitorLeft M z m d).pairLeft («G» := 𝟙 N) (Iso.refl n)
  have w := (TransportsAction.idLeft M z (𝟙 (z ⊙ₗ m))).pairLeft («G» := L)
    (N.relativeLeftUnitor_pure d n)
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at w
  have r := (TransportsAction.assocLeftCore M (I) N z m d n).trans w rfl
  refine (l.post (β m d n) (β (z ⊙ₗ m) d n) ?_).compare r
  rw [Category.assoc]
  exact (T).outer.balance_left z m d n

theorem right (m : M.carrier) (d : D) (n : N.carrier) (z : E) :
    let f := ((V).outer.rightIso (mn m d) n z).hom
    μₗ (F).obj.toFunctor (mop z) (x m d n) ≫ (F).obj.toFunctor.map f ≫ e m d (n ⊙ᵣ z) =
      (e m d n) ⊵ᵣ z ≫ μₗ (G).obj.toFunctor (mop z) (x m d n) ≫ (G).obj.toFunctor.map f := by
  have l := TransportsAction.pairRight («F» := R) (M.relativeRightUnitor_pure m d)
    (TransportsAction.idRight N z (𝟙 (n ⊙ᵣ z)))
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at l
  have w := TransportsAction.pairRight («F» := 𝟙 M) (Iso.refl m)
    (TransportsAction.leftUnitorRight N d n z)
  have r := (TransportsAction.assocRightCore M (I) N z m d n).trans w rfl
  refine (l.post (β m d n) (β m d (n ⊙ᵣ z)) ?_).compare r
  let Z := MonoidalRightAction.actionRight N.carrier z
  change ((T).outer.rightIso (m ⊙ᵣ d) n z).hom ≫ (β m d (n ⊙ᵣ z)).hom =
    (β m d n).hom ⊵ᵣ z ≫ ((T).outer.rightIso m (d ⊙ₗ n) z).hom ≫
      ((B).second m).map (δₗ Z d n)
  erw [← Category.assoc, ← (T).outer.balance_right m d n z, Category.assoc, Category.assoc,
    ← Functor.map_comp, μₗ_comp_δₗ, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end Triangle

/-- Existence and uniqueness of the bimodule comparison whose pure
component is the middle balancing. -/
theorem existsUnique_relativeTriangle :
    ∃! i : (F) ≅ (G), ∀ m d n, i.hom.hom.hom.app (x m d n) = e m d n :=
  existsUnique_iso_of_triples M (I) N («F» := F) («G» := G) (M.trianglePoint N)
    (Triangle.natural M N) (Triangle.balance₁ M N) (Triangle.balance₂ M N)
    (Triangle.left M N) (Triangle.right M N)

/-- The invertible triangle 2-cell `ρ ⊠ id ≅ α ≫ (id ⊠ λ)`. -/
def relativeTriangle : (F) ≅ (G) :=
  (M.existsUnique_relativeTriangle N).exists.choose

theorem relativeTriangle_app (m : M.carrier) (d : D) (n : N.carrier) :
    (M.relativeTriangle N).hom.hom.hom.app (x m d n) = e m d n :=
  (M.existsUnique_relativeTriangle N).exists.choose_spec m d n

/-- The triangle's component is precisely the balancing after transport. -/
@[reassoc] theorem relativeTriangle_pure (m : M.carrier) (d : D) (n : N.carrier) :
    (M.relativeTriangle N).hom.hom.hom.app (x m d n) ≫ (b m d n).hom =
      (a m d n).hom ≫ (β m d n).hom := by
  rw [relativeTriangle_app]
  simp only [trianglePoint, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end CatLib.FiniteSemisimpleBimoduleCategory
