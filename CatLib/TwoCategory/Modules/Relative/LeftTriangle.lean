/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:59:23 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.TransportUnitor
public import CatLib.TwoCategory.Modules.Relative.TransportAssociator
public import CatLib.TwoCategory.Modules.Relative.TransportTensor
public import CatLib.TwoCategory.Modules.Relative.TripleDensity

/-! # The outer left triangle for the relative Deligne product

The comparison between reassociating before applying the left unitor
and applying the left unitor first is the outer left lineator on pure
objects. The axioms for the pairing extend it over the triple product.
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

local notation "I" => regular k C
local notation "T" => M.relativeTensor N
local notation "U" => (I).relativeTensor M
local notation "V" => ((I).relativeProduct M).relativeTensor N
local notation "S" => (I).relativeTensor (M.relativeProduct N)
local notation "B" => (T).tensor.obj
local notation "u₀" => (U).tensor.obj
local notation "v₀" => (V).tensor.obj
local notation "s₀" => (S).tensor.obj
local notation "X" => ((I).relativeProduct M).relativeProduct N
local notation "Y" => (M.relativeProduct N)
local notation "A" => ((I).relativeAssociator M N).hom
local notation "L" => M.relativeLeftUnitor.hom
local notation "K" => (Y).relativeLeftUnitor.hom
local notation "cm" c:max m:max => (I).exterior M c m
local notation "mn" m:max n:max => M.exterior N m n
local notation "src" c:max m:max n:max => ((I).relativeProduct M).exterior N (cm c m) n
local notation "λ₀" c:max m:max n:max => (T).outer.leftIso c m n

abbrev leftTriangleLong : X ⟶ Y := (A) ≫ (K)
abbrev leftTriangleShort : X ⟶ Y := tensorMap (V) (T) (L) (𝟙 N)

local notation "F" => M.leftTriangleLong N
local notation "G" => M.leftTriangleShort N

def leftTriangleLongPoint (c : C) (m : M.carrier) (n : N.carrier) :
    (F).obj.toFunctor.obj (src c m n) ≅ c ⊙ₗ (mn m n) :=
  compPoint (A) (K) ((I).relativeAssociator_pure M N c m n)
    ((Y).relativeLeftUnitor_pure c (mn m n))

def leftTriangleShortPoint (c : C) (m : M.carrier) (n : N.carrier) :
    (G).obj.toFunctor.obj (src c m n) ≅ M.exterior N (c ⊙ₗ m) n :=
  tensorPoint (L) (𝟙 N) (M.relativeLeftUnitor_pure c m) (Iso.refl n)

local notation "a" c:max m:max n:max => M.leftTriangleLongPoint N c m n
local notation "b" c:max m:max n:max => M.leftTriangleShortPoint N c m n

/-- The left lineator in the two presentations of an exterior triple. -/
def leftTrianglePoint (c : C) (m : M.carrier) (n : N.carrier) :
    (F).obj.toFunctor.obj (src c m n) ≅ (G).obj.toFunctor.obj (src c m n) :=
  ((a c m n) ≪≫ (λ₀ c m n)) ≪≫ (b c m n).symm

local notation "e" c:max m:max n:max => (M.leftTrianglePoint N c m n).hom

namespace LeftTriangle

theorem natural {c c' : C} {m m' : M.carrier} {n n' : N.carrier}
    (f : c ⟶ c') (g : m ⟶ m') (h : n ⟶ n') :
    (F).obj.toFunctor.map ((v₀).toFunctor.map ((u₀).toFunctor.map (f ×ₘ g) ×ₘ h)) ≫ e c' m' n' =
      e c m n ≫ (G).obj.toFunctor.map ((v₀).toFunctor.map ((u₀).toFunctor.map (f ×ₘ g) ×ₘ h)) := by
  have l := (Transports.assoc (I) M N f g h).trans
    (Transports.leftUnitor (Y) f ((B).toFunctor.map (g ×ₘ h)))
  have r := (Transports.leftUnitor M f g).pair (Transports.id (M := N) h)
  refine (l.post (λ₀ c m n) (λ₀ c' m' n') ?_).compare r
  let := (T).outer.leftLinear n'
  erw [MonoidalLeftAction.actionHom_def', Category.assoc,
    μₗ_naturality_left ((B).first n') f m', ← Category.assoc,
    (T).outer.left_map, Category.assoc]
  change _ ≫ _ ≫ (B).toFunctor.map (_ ×ₘ 𝟙 n') = _
  rw [← (B).toFunctor.map_comp, MonoidalLeftAction.actionHom_def']
  simp only [prod_comp, Category.comp_id]

theorem balance₁ (c y : C) (m : M.carrier) (n : N.carrier) :
    let f := ((v₀).first n).map ((u₀).balance c y m).hom
    (F).obj.toFunctor.map f ≫ e c (y ⊙ₗ m) n =
      e (c ⊗ y) m n ≫ (G).obj.toFunctor.map f := by
  have w := Transports.leftUnitor (Y) (𝟙 c) (λ₀ y m n).hom
  rw [MonoidalLeftAction.id_actionHom] at w
  have l := (Transports.assocBalance₁Core (I) M N y c m n).trans
    ((Transports.leftUnitorBalance (Y) c y (mn m n)).comp w)
  have r := (Transports.leftUnitorBalance M c y m).pair (Transports.id (M := N) (𝟙 n))
  refine (l.post (λ₀ (c ⊗ y) m n) (λ₀ c (y ⊙ₗ m) n) ?_).compare r
  let := (T).outer.leftLinear n
  rw [Category.assoc]
  exact (μₗ_associativity ((B).first n) c y m).symm

theorem balance₂ (c : C) (m : M.carrier) (y : D) (n : N.carrier) :
    let f := ((v₀).first n).map ((U).outer.rightIso c m y).inv ≫ ((v₀).balance (cm c m) y n).hom
    (F).obj.toFunctor.map f ≫ e c m (y ⊙ₗ n) =
      e c (m ⊙ᵣ y) n ≫ (G).obj.toFunctor.map f := by
  have w := Transports.leftUnitor (Y) (𝟙 c) ((B).balance m y n).hom
  rw [MonoidalLeftAction.id_actionHom] at w
  have l := (Transports.assocBalance₂Core (I) M N y c m n).trans w
  have r := Transports.balance (f := (U).outer.rightIso c m y)
    (f' := (μₗIso (MonoidalRightAction.actionRight M.carrier y) c m).symm)
    (g := Iso.refl _) (g' := Iso.refl _)
    (TransportsAction.leftUnitorRight M c m y) (TransportsAction.idLeft N y (𝟙 (y ⊙ₗ n)))
  unfold BalancedBifunctor.contract at r
  simp only [Iso.refl_hom, Iso.symm_inv, ← prod_id] at r
  erw [(v₀).toFunctor.map_id _, (B).toFunctor.map_id _, Category.comp_id, Category.comp_id] at r
  refine (l.post (λ₀ c (m ⊙ᵣ y) n) (λ₀ c m (y ⊙ₗ n)) ?_).compare r
  exact ((T).outer.balance_left c m y n).symm

theorem left (z c : C) (m : M.carrier) (n : N.carrier) :
    let f := ((V).outer.leftIso z (cm c m) n).hom ≫
      ((v₀).first n).map ((U).outer.leftIso z c m).hom
    μₗ (F).obj.toFunctor z (src c m n) ≫ (F).obj.toFunctor.map f ≫ e (z ⊗ c) m n =
      z ⊴ₗ e c m n ≫ μₗ (G).obj.toFunctor z (src c m n) ≫ (G).obj.toFunctor.map f := by
  have l := (TransportsAction.assocLeftCore (I) M N z c m n).trans
    (TransportsAction.leftUnitorLeft (Y) z c (mn m n)) rfl
  have r := (TransportsAction.leftUnitorLeft M z c m).pairLeft («G» := 𝟙 N) (Iso.refl n)
  refine (l.post (λ₀ c m n) (λ₀ (z ⊗ c) m n) ?_).compare r
  let := (T).outer.leftLinear n
  exact (μₗ_associativity_inv ((B).first n) z c m).symm

theorem right (c : C) (m : M.carrier) (n : N.carrier) (z : E) :
    let f := ((V).outer.rightIso (cm c m) n z).hom
    μₗ (F).obj.toFunctor (mop z) (src c m n) ≫ (F).obj.toFunctor.map f ≫ e c m (n ⊙ᵣ z) =
      (e c m n) ⊵ᵣ z ≫ μₗ (G).obj.toFunctor (mop z) (src c m n) ≫ (G).obj.toFunctor.map f := by
  have w := Transports.leftUnitor (Y) (𝟙 c) ((T).outer.rightIso m n z).hom
  rw [MonoidalLeftAction.id_actionHom] at w
  have l := (TransportsAction.assocRightCore (I) M N z c m n).trans
    ((TransportsAction.leftUnitorRight (Y) c (mn m n) z).comp w) rfl
  have r := TransportsAction.pairRight («F» := L) (M.relativeLeftUnitor_pure c m)
    (TransportsAction.idRight N z (𝟙 (n ⊙ᵣ z)))
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at r
  refine (l.post (λ₀ c m n) (λ₀ c m (n ⊙ᵣ z)) ?_).compare r
  let Z := MonoidalRightAction.actionRight (Y).carrier z
  apply (cancel_epi (μₗ Z c (mn m n))).mp
  rw [Category.assoc (δₗ Z c (mn m n)), μₗ_comp_δₗ_assoc]
  exact ((T).outer.interchange c m n z).symm

end LeftTriangle

theorem existsUnique_relativeLeftTriangle :
    ∃! i : (F) ≅ (G), ∀ c m n, i.hom.hom.hom.app (src c m n) = e c m n :=
  existsUnique_iso_of_triples (I) M N («F» := F) («G» := G) (M.leftTrianglePoint N)
    (LeftTriangle.natural M N) (LeftTriangle.balance₁ M N) (LeftTriangle.balance₂ M N)
    (LeftTriangle.left M N) (LeftTriangle.right M N)

/-- Compare reassociation followed by the left unitor with application
of the left unitor on the first two factors. -/
def relativeLeftTriangle : (F) ≅ (G) :=
  (M.existsUnique_relativeLeftTriangle N).exists.choose

theorem relativeLeftTriangle_app (c : C) (m : M.carrier) (n : N.carrier) :
    (M.relativeLeftTriangle N).hom.hom.hom.app (src c m n) = e c m n :=
  (M.existsUnique_relativeLeftTriangle N).exists.choose_spec c m n

end CatLib.FiniteSemisimpleBimoduleCategory
