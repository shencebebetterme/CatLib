/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:01:29 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.TransportUnitor
public import CatLib.TwoCategory.Modules.Relative.TransportAssociator
public import CatLib.TwoCategory.Modules.Relative.TransportTensor
public import CatLib.TwoCategory.Modules.Relative.TripleDensity

/-! # The outer right triangle for the relative Deligne product

The comparison between the right unitor and reassociation followed
by the right unitor is the outer right lineator on pure objects. The axioms for the pairing extend it over the triple product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.LeftLinear Functor.LaxRightLinear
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

local notation "I" => regular k E
local notation "T" => M.relativeTensor N
local notation "V" => (M.relativeProduct N).relativeTensor (I)
local notation "W" => N.relativeTensor (I)
local notation "S" => M.relativeTensor (N.relativeProduct (I))
local notation "B" => (T).tensor.obj
local notation "v₀" => (V).tensor.obj
local notation "w₀" => (W).tensor.obj
local notation "s₀" => (S).tensor.obj
local notation "X" => (M.relativeProduct N).relativeProduct (I)
local notation "Y" => (M.relativeProduct N)
local notation "A" => (M.relativeAssociator N (I)).hom
local notation "R" => N.relativeRightUnitor.hom
local notation "K" => tensorMap (S) (T) (𝟙 M) (R)
local notation "mn" m:max n:max => M.exterior N m n
local notation "src" m:max n:max z:max => (M.relativeProduct N).exterior (I) (mn m n) z
local notation "ρ₀" m:max n:max z:max => (T).outer.rightIso m n z

abbrev rightTriangleShort : X ⟶ Y := (Y).relativeRightUnitor.hom
abbrev rightTriangleLong : X ⟶ Y := (A) ≫ (K)

local notation "F" => M.rightTriangleShort N
local notation "G" => M.rightTriangleLong N

def rightTriangleShortPoint (m : M.carrier) (n : N.carrier) (z : E) :
    (F).obj.toFunctor.obj (src m n z) ≅ (mn m n) ⊙ᵣ z :=
  (Y).relativeRightUnitor_pure (mn m n) z

def rightTriangleLongPoint (m : M.carrier) (n : N.carrier) (z : E) :
    (G).obj.toFunctor.obj (src m n z) ≅ M.exterior N m (n ⊙ᵣ z) :=
  compPoint (A) (K) (M.relativeAssociator_pure N (I) m n z)
    (tensorPoint (𝟙 M) (R) (Iso.refl m) (N.relativeRightUnitor_pure n z))

local notation "a" m:max n:max z:max => M.rightTriangleShortPoint N m n z
local notation "b" m:max n:max z:max => M.rightTriangleLongPoint N m n z

/-- The right lineator in the two presentations of an exterior triple. -/
def rightTrianglePoint (m : M.carrier) (n : N.carrier) (z : E) :
    (F).obj.toFunctor.obj (src m n z) ≅ (G).obj.toFunctor.obj (src m n z) :=
  ((a m n z) ≪≫ (ρ₀ m n z)) ≪≫ (b m n z).symm

local notation "e" m:max n:max z:max => (M.rightTrianglePoint N m n z).hom

namespace RightTriangle

theorem natural {m m' : M.carrier} {n n' : N.carrier} {z z' : E}
    (f : m ⟶ m') (g : n ⟶ n') (h : z ⟶ z') :
    (F).obj.toFunctor.map ((v₀).toFunctor.map ((B).toFunctor.map (f ×ₘ g) ×ₘ h)) ≫ e m' n' z' =
      e m n z ≫ (G).obj.toFunctor.map ((v₀).toFunctor.map ((B).toFunctor.map (f ×ₘ g) ×ₘ h)) := by
  have l := Transports.rightUnitor (Y) ((B).toFunctor.map (f ×ₘ g)) h
  have r := (Transports.assoc M N (I) f g h).trans
    ((Transports.id (M := M) f).pair (Transports.rightUnitor N g h))
  refine (l.post (ρ₀ m n z) (ρ₀ m' n' z') ?_).compare r
  let := (T).outer.rightLinear m'
  erw [MonoidalRightAction.actionHom_def, Category.assoc,
    μᵣ_naturality_right ((B).second m') n' h, ← Category.assoc,
    (T).outer.right_map, Category.assoc]
  change _ ≫ _ ≫ (B).toFunctor.map (𝟙 m' ×ₘ _) = _
  rw [← (B).toFunctor.map_comp, MonoidalRightAction.actionHom_def]
  simp only [prod_comp, Category.comp_id]

theorem balance₁ (m : M.carrier) (y : D) (n : N.carrier) (z : E) :
    let f := ((v₀).first z).map ((B).balance m y n).hom
    (F).obj.toFunctor.map f ≫ e m (y ⊙ₗ n) z =
      e (m ⊙ᵣ y) n z ≫ (G).obj.toFunctor.map f := by
  have l := Transports.rightUnitor (Y) ((B).balance m y n).hom (𝟙 z)
  rw [MonoidalRightAction.actionHom_id] at l
  have w := Transports.balance (f := Iso.refl _) (f' := Iso.refl _)
    (g := (W).outer.leftIso y n z)
    (g' := μₗIso (MonoidalRightAction.actionRight N.carrier z) y n)
    (TransportsAction.idRight M y (𝟙 (m ⊙ᵣ y))) (TransportsAction.rightUnitorLeft N y n z)
  unfold BalancedBifunctor.contract at w
  simp only [Iso.refl_inv, ← prod_id] at w
  erw [(s₀).toFunctor.map_id _, (B).toFunctor.map_id _, Category.id_comp, Category.id_comp] at w
  have r := (Transports.assocBalance₁Core M N (I) y m n z).trans w
  refine (l.post (ρ₀ (m ⊙ᵣ y) n z) (ρ₀ m (y ⊙ₗ n) z) ?_).compare r
  exact ((T).outer.balance_right m y n z).symm

theorem balance₂ (m : M.carrier) (n : N.carrier) (y z : E) :
    let f := ((v₀).first z).map ((T).outer.rightIso m n y).inv ≫ ((v₀).balance (mn m n) y z).hom
    (F).obj.toFunctor.map f ≫ e m n (y ⊗ z) =
      e m (n ⊙ᵣ y) z ≫ (G).obj.toFunctor.map f := by
  have w := Transports.rightUnitor (Y) (ρ₀ m n y).inv (𝟙 z)
  rw [MonoidalRightAction.actionHom_id] at w
  have l := w.comp (Transports.rightUnitorBalance (Y) (mn m n) y z)
  have r := (Transports.assocBalance₂Core M N (I) y m n z).trans
    ((Transports.id (M := M) (𝟙 m)).pair (Transports.rightUnitorBalance N n y z))
  refine (l.post (ρ₀ m (n ⊙ᵣ y) z) (ρ₀ m n (y ⊗ z)) ?_).compare r
  let := (T).outer.rightLinear m
  apply (cancel_epi ((ρ₀ m n y).hom ⊵ᵣ z)).mp
  rw [Category.assoc ((ρ₀ m n y).inv ⊵ᵣ z), MonoidalRightAction.hom_inv_actionHomLeft_assoc]
  exact (μᵣ_associativity_inv ((B).second m) n y z).symm

theorem left (c : C) (m : M.carrier) (n : N.carrier) (z : E) :
    let f := ((V).outer.leftIso c (mn m n) z).hom ≫
      ((v₀).first z).map ((T).outer.leftIso c m n).hom
    μₗ (F).obj.toFunctor c (src m n z) ≫ (F).obj.toFunctor.map f ≫ e (c ⊙ₗ m) n z =
      c ⊴ₗ e m n z ≫ μₗ (G).obj.toFunctor c (src m n z) ≫ (G).obj.toFunctor.map f := by
  have w := Transports.rightUnitor (Y) ((T).outer.leftIso c m n).hom (𝟙 z)
  rw [MonoidalRightAction.actionHom_id] at w
  have l := (TransportsAction.rightUnitorLeft (Y) c (mn m n) z).comp w
  have t := (TransportsAction.idLeft M c (𝟙 (c ⊙ₗ m))).pairLeft («G» := R)
    (N.relativeRightUnitor_pure n z)
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at t
  have r := (TransportsAction.assocLeftCore M N (I) c m n z).trans t rfl
  refine (l.post (ρ₀ m n z) (ρ₀ (c ⊙ₗ m) n z) ?_).compare r
  rw [Category.assoc]
  exact (T).outer.interchange c m n z

theorem right (m : M.carrier) (n : N.carrier) (y z : E) :
    let f := ((V).outer.rightIso (mn m n) y z).hom
    μₗ (F).obj.toFunctor (mop z) (src m n y) ≫ (F).obj.toFunctor.map f ≫ e m n (y ⊗ z) =
      (e m n y) ⊵ᵣ z ≫ μₗ (G).obj.toFunctor (mop z) (src m n y) ≫ (G).obj.toFunctor.map f := by
  have l := TransportsAction.rightUnitorRight (Y) (mn m n) y z
  have w := TransportsAction.pairRight («F» := 𝟙 M) (Iso.refl m)
    (TransportsAction.rightUnitorRight N n y z)
  have r := (TransportsAction.assocRightCore M N (I) z m n y).trans w rfl
  refine (l.post (ρ₀ m n y) (ρ₀ m n (y ⊗ z)) ?_).compare r
  let := (T).outer.rightLinear m
  exact (μᵣ_associativity_inv ((B).second m) n y z).symm

end RightTriangle

theorem existsUnique_relativeRightTriangle :
    ∃! i : (F) ≅ (G), ∀ m n z, i.hom.hom.hom.app (src m n z) = e m n z :=
  existsUnique_iso_of_triples M N (I) («F» := F) («G» := G) (M.rightTrianglePoint N)
    (RightTriangle.natural M N) (RightTriangle.balance₁ M N) (RightTriangle.balance₂ M N)
    (RightTriangle.left M N) (RightTriangle.right M N)

/-- Compare the right unitor on the product with reassociation followed
by the right unitor on the last two factors. -/
def relativeRightTriangle : (F) ≅ (G) :=
  (M.existsUnique_relativeRightTriangle N).exists.choose

theorem relativeRightTriangle_app (m : M.carrier) (n : N.carrier) (z : E) :
    (M.relativeRightTriangle N).hom.hom.hom.app (src m n z) = e m n z :=
  (M.existsUnique_relativeRightTriangle N).exists.choose_spec m n z

end CatLib.FiniteSemisimpleBimoduleCategory
