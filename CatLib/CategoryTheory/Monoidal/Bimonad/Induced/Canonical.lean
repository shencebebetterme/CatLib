/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:57:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.InducedExactness
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.CofreeExactness

/-! # The comparison into the canonical cotensor product of Lemma 6.3 -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Exactness
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
open Induced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C}
variable (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal] (p : B a)
local notation "H" => F.obj (𝟙_ C)
attribute [local instance] coalgebra
open LaxCentralCoalgebra
local notation "J" => Equivalence.functor (K a)
variable [∀ X, IsIso (u a X)] [(Comonad.comparison a).IsEquivalence]

def chosen (p : B a) : Cotensor H := by
  have := p.target.eq
  exact Cotensor.ofCoreflexive (central a) (cocommutative a) p.target.left p.target.right

local notation "S" => chosen a p

def split (X Y : C) : (J).obj (X ⊗ Y) ⟶ (S).obj ((J).obj X) ((J).obj Y) :=
  (S).lift (δ F X Y) (K_product a X Y (middle a p)).condition
    (K_product a X Y (middle a p)).coaction

@[reassoc] theorem split_i (X Y : C) :
    (split a p X Y).f ≫ (S).i ((J).obj X) ((J).obj Y) = δ F X Y :=
  ((S).p _ _).fac _ _

instance split_iso (X Y : C) : IsIso (split a p X Y) := by
  let P := K_product a X Y (middle a p)
  let Q := (S).p ((J).obj X) ((J).obj Y)
  refine @Comonad.coalgebra_iso_of_iso _ _ _ _ _ _ ?_
  let E := P.limit.conePointUniqueUpToIso Q.limit
  have t : (split a p X Y).f = E.hom := by
    rw [← cancel_mono Q.incl]
    exact (split_i a p X Y).trans (P.limit.conePointUniqueUpToIso_hom_comp Q.limit
      WalkingParallelPair.zero).symm
  rw [t]
  infer_instance

def unitMap : (J).obj (𝟙_ C) ⟶ Cotensor.unit H where
  f := 𝟙 H
  h := by
    change ((J).obj (𝟙_ C)).a ≫ H ◁ 𝟙 H = 𝟙 H ≫ l F (𝟙_ C)
    erw [K_co,whiskerLeft_id,comp_id,id_comp]

omit [U.Monoidal] [a.IsMonoidal] in
instance unitMap_iso : IsIso (unitMap a) := by
  refine @Comonad.coalgebra_iso_of_iso _ _ _ _ _ _ ?_
  change IsIso (𝟙 H)
  infer_instance

end CatLib.Bimonad.Exactness
