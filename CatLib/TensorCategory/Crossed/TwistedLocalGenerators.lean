/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:53:48 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalBraiding
public import CatLib.TensorCategory.Condensation.FreeBraiding
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Crossings on the free generators under Galois descent

The equivariance on a free module fixes its generators. Consequently,
when one braids past such a generator, the degree in (8.108) disappears.
Testing on the two free generators recovers the ambient braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra

open CategoryTheory MonoidalCategory BraidedCategory RightModules
open Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C G : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] [Group G] (A : Mon C) [IsCommMonObj A.X] (ρ : G →* End A)

local notation "D" => RightModules A.X
local notation "T" => rightModuleMonad A.X
local notation "F" => Monad.free (T)

/-- The crossing on a generator of `F(Y)` is the ordinary ambient crossing. -/
def OnFreeGenerator (Y : C) (M : D) (e : M ⊗ (F).obj Y ⟶ (F).obj Y ⊗ M) : Prop :=
  M.A ◁ (T).η.app Y ≫ tensorQuotient M ((F).obj Y) ≫ e.f =
    (β_ M.A Y).hom ≫ (T).η.app Y ▷ M.A ≫ tensorQuotient ((F).obj Y) M

/-- For a homogeneous object the equivariance in the gauging formula
acts by the identity on the generator, regardless of its degree. -/
theorem onFreeGenerator_homogeneous (Y : C) (M : D) (g : G)
    (c : M ⊗ (F).obj Y ⟶ (twist A ρ g).obj ((F).obj Y) ⊗ M)
    (hc : tensorQuotient M ((F).obj Y) ≫ c.f =
      (β_ M.A ((F).obj Y).A).hom ≫ tensorQuotient ((twist A ρ g).obj ((F).obj Y)) M) :
    OnFreeGenerator A Y M (c ≫ (freeIso A ρ Y g).hom ▷ M) := by
  unfold OnFreeGenerator
  erw [Monad.Algebra.comp_f, ← Category.assoc (tensorQuotient M _), hc,
    Category.assoc, quotient_whiskerRight, braiding_naturality_right_assoc,
    ← comp_whiskerRight_assoc, free_unit_invariant]
  rfl

/-- Extend the generator formula from simple modules to finite sums. -/
theorem onFreeGenerator_of_simple (Y : C) (e : tensorRight ((F).obj Y) ≅ tensorLeft ((F).obj Y))
    (M : D) (ss : IsFiniteSemisimple M)
    (hs : ∀ i : SimpleClass D, OnFreeGenerator A Y i.rep (e.hom.app i.rep)) :
    OnFreeGenerator A Y M (e.hom.app M) := by
  unfold OnFreeGenerator
  apply Semisimple.map_ext_simple ((T).forget ⋙ tensorRight Y) ss
  intro i f
  have nat : f ▷ (F).obj Y ≫ e.hom.app M = e.hom.app i.rep ≫ (F).obj Y ◁ f :=
    e.hom.naturality f
  have h := hs i
  unfold OnFreeGenerator at h
  change f.f ▷ Y ≫ _ = f.f ▷ Y ≫ _
  erw [← whisker_exchange_assoc, ← quotient_whiskerRight_assoc A f ((F).obj Y), ← Monad.Algebra.comp_f,
    nat, Monad.Algebra.comp_f, ← Category.assoc (tensorQuotient i.rep _), ← Category.assoc,
    h, Category.assoc, Category.assoc, quotient_whiskerLeft A ((F).obj Y) f, braiding_naturality_left_assoc,
    whisker_exchange_assoc]
  rfl

/-- Agreement on generators of the second free module fixes the exchange
between two free modules under the inverse tensorator. -/
theorem freeCotensorator_exchange (Y : C) (e : tensorRight ((F).obj Y) ≅ tensorLeft ((F).obj Y))
    (X : C)
    (h : OnFreeGenerator A Y ((F).obj X) (e.hom.app ((F).obj X))) :
    δ (F) X Y ≫ e.hom.app ((F).obj X) = (F).map (β_ X Y).hom ≫ δ (F) Y X := by
  apply ((T).adj.homEquiv _ _).injective
  simp only [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk, Monad.Algebra.comp_f]
  rw [unit_freeCotensorator_assoc]
  change _ = (T).η.app _ ≫ (T).map (β_ X Y).hom ≫ _
  rw [← (T).η.naturality_assoc, unit_freeCotensorator]
  unfold OnFreeGenerator at h
  erw [MonoidalCategory.tensorHom_def, Category.assoc, h, braiding_naturality_left_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc]
  rfl

end CatLib.GaloisAlgebra
