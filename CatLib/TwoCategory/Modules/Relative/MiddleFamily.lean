/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:55:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBimoduleFamily
public import CatLib.TensorCategory.Module.RelativeMiddle
public import CatLib.TensorCategory.Module.PairingLineators

/-! # Middle transformations as left module families

A map of the middle insertion into its postcomposition by H
is equivalent to a left module family with the first input free.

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
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe v u

variable {k : Type*} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] [FiniteMultitensorCategory k E]
    {M : FiniteBimoduleCategory.{max v u,v} k C D} {N : FiniteBimoduleCategory.{max v u,v} k D E}
    {P : FiniteBimoduleCategory.{max v u,v} k C E}
    (T : BimoduleTensorProduct.{v,max v u} k C D E M.carrier N.carrier P.carrier)
    {m : M.carrier} {n : N.carrier} {F : M.endCat} {H : P.endCat} {f : m ⟶ (M.eval m).obj F}

local notation "B" => T.tensor.obj
local notation "R" => (T.toRelativeDeligneTensorProduct.middle m n).obj
local notation "U" => (M.endEmbedding.obj F).unmop
local notation "J" => (P.endEmbedding.obj H).unmop
local notation "L" => (T.outer.leftSlice n).toFunctor
local notation "W" => ((T.outer.leftSlice n).comp (J).toModuleFunctor).toFunctor

/-- The first step in lifting a transformation of the middle insertion. -/
theorem IsFreeEnd.existsUnique_first (h : IsFreeEnd F f)
    (a : (R) ⟶ (R) ⋙ P.underlying.obj H) :
    ∃! ρ : (U).toFunctor ⋙ (B).first n ⟶ (B).first n ⋙ (J).toFunctor,
      (∀ (X : C) (x : M.carrier), (T.outer.leftIso X ((U).toFunctor.obj x) n).inv ≫
        X ⊴ₗ ρ.app x = ((B).first n).map (μₗ (U).toFunctor X x) ≫
          ρ.app (X ⊙ₗ x) ≫ (J).toFunctor.map (T.outer.leftIso X x n).inv ≫
            δₗ (J).toFunctor X ((B).toFunctor.obj (x,n))) ∧
      ∀ Y : D, ((B).first n).map (f ⊵ᵣ Y ≫ μₗ (U).toFunctor (mop Y) m) ≫
        ρ.app (m ⊙ᵣ Y) = a.app Y := by
  let t : actionRight Dᴹᵒᵖ m ⋙ (L) ⟶ actionRight Dᴹᵒᵖ m ⋙ (W) :=
    CategoryTheory.Functor.whiskerLeft (unmopFunctor D) a
  have l : rightExactLinear k M.carrier P.carrier (L) := T.tensor.property.1 n
  have w : rightExactLinear k M.carrier P.carrier (W) :=
    rightExactLinear_comp k P.carrier l (P.underlying_rightExact H)
  obtain ⟨ρ, ⟨eq,v⟩, uniq⟩ := h.existsUnique_leftFamily P.leftBy l w t
  refine ⟨ρ, ⟨eq, fun Y => v (mop Y)⟩, ?_⟩
  intro σ hσ
  exact uniq σ ⟨hσ.1,fun Y => hσ.2 Y.unmop⟩


/-- The balancing is natural as a function of the inserted object. -/
def balanceMiddle (x : M.carrier) (y : N.carrier) :
    MonoidalRightAction.actionLeft D x ⋙ (B).first y ≅
      actionRight D y ⋙ (B).second x :=
  NatIso.ofComponents (fun Z => (B).balance x Z y) (fun {Z Z'} a => by
    change (B).toFunctor.map ((x ⊴ᵣ a) ×ₘ 𝟙 y) ≫ ((B).balance x Z' y).hom =
      ((B).balance x Z y).hom ≫ (B).toFunctor.map (𝟙 x ×ₘ (a ⊵ₗ y))
    simpa using (B).naturality (𝟙 x) a (𝟙 y))

variable (ρ : (M.endEmbedding.obj F).unmop.toFunctor ⋙ T.tensor.obj.first n ⟶
    T.tensor.obj.first n ⋙ (P.endEmbedding.obj H).unmop.toFunctor)

local notation "W₁" => (U).toFunctor
local notation "V" => (J).toFunctor
local notation "M₁" x:max => MonoidalRightAction.actionLeft D x

/-- The family on the left translates of n obtained by balancing a map
on the slice with second input n. -/
def rightSeed (x : M.carrier) :
    actionRight D n ⋙ (B).second ((W₁).obj x) ⟶ actionRight D n ⋙ (B).second x ⋙ (V) := by
  let l : (M₁ ((W₁).obj x)) ⟶ (M₁ x) ⋙ (W₁) :=
    ⟨fun d => μₗ (W₁) (mop d) x, fun _ _ a => μₗ_naturality_left (W₁) a.mop x⟩
  exact (balanceMiddle T ((W₁).obj x) n).inv ≫
    CategoryTheory.Functor.whiskerRight l ((B).first n) ≫
    CategoryTheory.Functor.whiskerLeft (M₁ x) ρ ≫
    CategoryTheory.Functor.whiskerRight (balanceMiddle T x n).hom (V)

theorem rightSeed_balanced (x : M.carrier) (d : D) :
    ((B).balance ((W₁).obj x) d n).hom ≫ (rightSeed T ρ x).app d =
      ((B).first n).map (μₗ (W₁) (mop d) x) ≫ ρ.app (x ⊙ᵣ d) ≫
        (V).map ((B).balance x d n).hom := by
  rw [← Iso.eq_inv_comp]
  rfl

variable {G : N.endCat} {g : n ⟶ (N.eval n).obj G}
local notation "Z" => (N.endEmbedding.obj G).unmop.toFunctor
local notation "K" x:max => (T.outer.rightSlice x).toFunctor
local notation "K₀" x:max => ((T.outer.rightSlice x).comp (J).asRight).toFunctor

/-- Extend each row separately across the second action. -/
theorem IsFreeEnd.existsUnique_second (h : IsFreeEnd G g) (x : M.carrier) :
    ∃! θ : (Z) ⋙ (B).second ((W₁).obj x) ⟶ (B).second x ⋙ (V),
      (∀ (Y : E) (y : N.carrier), (T.outer.rightIso ((W₁).obj x) ((Z).obj y) Y).inv ≫
        θ.app y ⊵ᵣ Y = ((B).second ((W₁).obj x)).map (μₗ (Z) (mop Y) y) ≫
          θ.app (y ⊙ᵣ Y) ≫ (V).map (T.outer.rightIso x y Y).inv ≫
            δₗ (V) (mop Y) ((B).toFunctor.obj (x,y))) ∧
      ∀ d : D, ((B).second ((W₁).obj x)).map (d ⊴ₗ g ≫ μₗ (Z) d n) ≫
        θ.app (d ⊙ₗ n) = (rightSeed T ρ x).app d := by
  have l : rightExactLinear k N.carrier P.carrier (K ((W₁).obj x)) :=
    T.tensor.property.2 _
  have w : rightExactLinear k N.carrier P.carrier (K₀ x) :=
    rightExactLinear_comp k P.carrier (T.tensor.property.2 x) (P.underlying_rightExact H)
  obtain ⟨θ, ⟨eq,v⟩, uniq⟩ :=
    h.existsUnique_rightFamily (fun Y => P.rightBy Y.unmop) l w (rightSeed T ρ x)
  refine ⟨θ, ⟨fun Y => eq (mop Y), v⟩, ?_⟩
  intro σ hσ
  exact uniq σ ⟨fun Y => hσ.1 Y.unmop,hσ.2⟩

theorem rightSeed_unit (x : M.carrier) :
    (rightSeed T ρ x).app (𝟙_ D) ≫ (V).map (((B).second x).map (λₗ[D] n).hom) =
      ((B).second ((W₁).obj x)).map (λₗ[D] n).hom ≫ ρ.app x := by
  have unit (y : M.carrier) :
      ((B).balance y (𝟙_ D) n).hom ≫ ((B).second y).map (λₗ[D] n).hom =
        ((B).first n).map (ρᵣ[D] y).hom := (B).unit y n
  have nat : ((B).first n).map ((W₁).map (ρᵣ[D] x).hom) ≫ ρ.app x =
      ρ.app (x ⊙ᵣ 𝟙_ D) ≫ (V).map (((B).first n).map (ρᵣ[D] x).hom) :=
    ρ.naturality (ρᵣ[D] x).hom
  have w : μₗ (W₁) (mop (𝟙_ D)) x ≫ (W₁).map (ρᵣ[D] x).hom =
      (ρᵣ[D] ((W₁).obj x)).hom := (μₗ_unitality (C := Dᴹᵒᵖ) (W₁) x).symm
  apply (cancel_epi ((B).balance ((W₁).obj x) (𝟙_ D) n).hom).mp
  erw [← Category.assoc, rightSeed_balanced, Category.assoc, Category.assoc,
    ← (V).map_comp, unit, ← nat, ← CategoryTheory.Functor.map_comp_assoc, w,
    ← Category.assoc, unit]

theorem rightSeed_recover (x : M.carrier)
    (θ : (Z) ⋙ (B).second ((W₁).obj x) ⟶ (B).second x ⋙ (V))
    (ht : ∀ d : D, ((B).second ((W₁).obj x)).map (d ⊴ₗ g ≫ μₗ (Z) d n) ≫
        θ.app (d ⊙ₗ n) = (rightSeed T ρ x).app d) :
    ((B).second ((W₁).obj x)).map g ≫ θ.app n = ρ.app x := by
  have nat : ((B).second ((W₁).obj x)).map ((Z).map (λₗ[D] n).hom) ≫ θ.app n =
      θ.app ((𝟙_ D) ⊙ₗ n) ≫ (V).map (((B).second x).map (λₗ[D] n).hom) :=
    θ.naturality (λₗ[D] n).hom
  have e := rightSeed_unit T ρ x
  erw [← ht, Category.assoc, ← nat, ← CategoryTheory.Functor.map_comp_assoc,
    Category.assoc, ← μₗ_unitality, ← actionUnitIso_hom_naturality,
    CategoryTheory.Functor.map_comp, Category.assoc, cancel_epi] at e
  exact e

end CatLib.FiniteBimoduleCategory
