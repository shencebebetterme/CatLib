/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:16:08 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalCrossing
public import CatLib.TensorCategory.Deequivariantization.EquivariantBaseChange
public import CatLib.TensorCategory.Condensation.AlgebraIso
public import CatLib.FusionCategory.Center.IdentityAutTransport

/-! # Base change for the twisted-local construction

An equivariant comparison of commutative algebras under a braided tensor
functor preserves twisted-locality. If the functor preserves coequalizers,
it also intertwines the induced crossings.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra

open CategoryTheory MonoidalCategory BraidedCategory Limits
open Functor.LaxMonoidal CentralMonObj
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D G : Type*} [Group G] [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {A : Mon C} {B : Mon D} [IsCommMonObj A.X] [IsCommMonObj B.X]

local instance baseSource : CentralMonObj A.X := RightModules.braidedCentralMonObj A
local instance baseTarget : CentralMonObj B.X := RightModules.braidedCentralMonObj B

/-- Any algebra identification under a braided tensor functor respects
the central structures arising from the two ambient braidings. -/
def braidedBaseChange (j : B ≅ F.mapMon.obj A) : BaseChange F A B where
  algebra := j
  central X := by
    change (β_ B.X (F.obj X)).hom ≫ F.obj X ◁ j.hom.hom ≫ μ F X A.X =
      j.hom.hom ▷ F.obj X ≫ μ F A.X X ≫ F.map (β_ A.X X).hom
    erw [← Category.assoc, ← braiding_naturality_left, Category.assoc,
      Functor.LaxBraided.braided]
    rfl

variable (e : BaseChange F A B) (ρ : G →* End A) (σ : G →* End B)
    (h : e.Intertwines ρ σ)

include h in
/-- The monodromy equation is preserved by braided scalar change. -/
theorem isTwistedLocal_map {g : G} {M : RightModules A.X} (loc : IsTwistedLocal A ρ g M) :
    IsTwistedLocal B σ g (e.functor.obj M) := by
  change (doubleBraiding (F.obj M.A) B.X).hom ≫ F.obj M.A ◁ e.algebra.hom.hom ≫
      μ F M.A A.X ≫ F.map M.a =
    F.obj M.A ◁ actHom B σ g⁻¹ ≫ F.obj M.A ◁ e.algebra.hom.hom ≫ μ F M.A A.X ≫ F.map M.a
  erw [← Category.assoc, doubleBraiding_naturality_right, Category.assoc,
    ← μ_map_doubleBraiding_assoc, ← F.map_comp, loc, F.map_comp,
    ← whiskerLeft_comp_assoc, h, whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [PreservesColimitsOfShape WalkingParallelPair F]

local notation "L" => e.functor

/-- The comparison of the two tensor products commutes with crossings
which are induced from the ambient braidings. -/
theorem crossing_map (g : G) (M N : RightModules A.X)
    (c : M ⊗ N ⟶ (twist A ρ g).obj N ⊗ M)
    (d : (L).obj M ⊗ (L).obj N ⟶ (twist B σ g).obj ((L).obj N) ⊗ (L).obj M)
    (hc : tensorQuotient M N ≫ c.f =
      (β_ M.A N.A).hom ≫ tensorQuotient ((twist A ρ g).obj N) M)
    (hd : tensorQuotient ((L).obj M) ((L).obj N) ≫ d.f =
      (β_ (F.obj M.A) (F.obj N.A)).hom ≫
        tensorQuotient ((twist B σ g).obj ((L).obj N)) ((L).obj M)) :
    μ (L) M N ≫ (L).map c =
      d ≫ (e.twistIso ρ σ h g N).hom ▷ (L).obj M ≫ μ (L) ((twist A ρ g).obj N) M := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (tensorQuotient ((L).obj M) ((L).obj N))).mp
  erw [← tensorHom_id, Monad.Algebra.comp_f, Monad.Algebra.comp_f, Monad.Algebra.comp_f,
    BaseChange.quotient_μ_assoc, ← Category.assoc _ d.f, hd, Category.assoc,
    tensorQuotient_natural_assoc, BaseChange.quotient_μ]
  change μ F M.A N.A ≫ F.map (tensorQuotient M N) ≫ F.map c.f =
    (β_ (F.obj M.A) (F.obj N.A)).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F N.A M.A ≫
      F.map (tensorQuotient ((twist A ρ g).obj N) M)
  erw [← F.map_comp, hc, F.map_comp, Functor.LaxBraided.braided_assoc, tensorHom_id,
    id_whiskerRight, Category.id_comp]

end CatLib.GaloisAlgebra
