/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:03:23 +08:00
-/
module

public import CatLib.TwoCategory.Local.Sums
public import CatLib.TwoCategory.Local.TwoVect.Classes
public import CatLib.TwoCategory.Local.Vacuum
public import CatLib.TwoCategory.TwoVect.Rank

/-! # Finiteness and the obstruction to a Lagrangian algebra

With finite semisimplicity of the ordinary module bicategory fixed,
the remaining finiteness problem is the number of module braidings up
to the action of module autoequivalences on each simple base. Separately,
even an unpointed biequivalence with 2Vect forces nondegeneracy.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [MultifusionCategory k C] [BraidedCategory C]

/-- A reduction of finite semisimplicity to an orbit finiteness condition
on simple ordinary module categories. -/
theorem finiteSemisimple_iff (h : FiniteSemisimple k (ModCat.{v,u} k C)) :
    FiniteSemisimple k (BraidedModCat.{v,u} k C) ↔
      ∀ M : ModCat.{v,u} k C, SimpleObject M → FiniteBraidingOrbits M := by
  refine ⟨fun l => (finiteSimpleObjects_iff h.finiteSimples).mp l.finiteSimples, fun fin => ?_⟩
  exact {
    complete := cauchyComplete h.complete
    decomposition := hasSimpleDecompositions h.decomposition
    finiteSimples := finiteSimpleObjects_of_orbits h.finiteSimples fin }

variable {D : Type u} [Category.{v} D] [BraidedFusionCategory k D]

omit [CharZero k] in
/-- Under any biequivalence with 2Vect the identity of a simple object
remains simple. Its target therefore has rank one, so its endomorphism
category also has rank one. -/
theorem rank_one_of_biequivalence {B : Type*} [Bicategory B] [∀ X Y : B, Abelian (X ⟶ Y)]
    (e : Biequivalence B (TwoVect.{w,w+1} k)) (X : B) [SimpleObject X] :
    Nat.card (SimpleClass (X ⟶ X)) = 1 := by
  let F := e.functor
  let := e.isBiequivalence.onHom X X
  let f := F.mapFunctor X X
  have a : Simple (F.map (𝟙 X)) := simple_obj f (𝟙 X)
  have r := (TwoVect.simple_iff_rank_one (F.obj X)).mp (Simple.of_iso (F.mapId X).symm)
  rw [Nat.card_congr (SimpleClass.equivOfEquivalence f.asEquivalence), TwoVect.rank_hom, r,
    one_mul]

/-- A necessary condition for the Lagrangian property in 2Vect. This uses
no assumption on how the biequivalence treats the tensor unit. -/
theorem nondegenerate_of_biequivalence
    (e : Biequivalence (BraidedModCat.{v,u} k D) (TwoVect.{w,w+1} k)) :
    IsMugerNondegenerate D := by
  let : SimpleObject (regular k D) := (simple_regular_iff k D).mpr (FusionCategory.simpleUnit k)
  exact (rankOne_iff k D).mp
    (Nat.card_eq_one_iff_unique.mp (rank_one_of_biequivalence e (regular k D))).1

end CatLib.TwoCategory.TwoVect.BraidedModCat
