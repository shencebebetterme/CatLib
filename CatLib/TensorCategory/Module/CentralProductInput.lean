module

public import CatLib.TensorCategory.Module.BimoduleTensorSource
public import CatLib.TensorCategory.Module.CentralProductTarget

/-! # Central translations under change of inputs

The central crossing on a pulled-back balanced bifunctor at `(m,n)`
is the crossing on the original bifunctor at `(Jm,Ln)` whenever the
two module functors preserve the comparisons. This holds before imposing
any universal property on the pairings.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.OuterActions
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C D E M N P M' N' : Type*}
    [Category* C] [Category* D] [Category* E] [Category* M] [Category* N]
    [Category* P] [Category* M'] [Category* N']
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [MonoidalLeftAction D N']
    [MonoidalRightAction E N']
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    [BimoduleCategory C D M'] [BimoduleCategory D E N']
    {B : BalancedBifunctor D M N P} (A : B.OuterActions C E)
    (J : BimoduleFunctor C D M' M) (L : BimoduleFunctor D E N' N)
local notation "T" => J.toFunctor
local notation "U" => L.toFunctor
local notation "Fm" m:max => J.toFunctor.obj m
local notation "Gn" n:max => L.toFunctor.obj n
local notation "B'" => B.precompose J.asRight.toFunctor L.toFunctor

/-- Compute the left lineator on the changed pairing. -/
theorem precompose_left (X : C) (m : M') (n : N') :
    ((A.precompose J L).leftIso X m n).hom =
      (A.leftIso X (Fm m) (Gn n)).hom ≫ (B.first (Gn n)).map (μₗ T X m) :=
  (A.pull_left J L n).choose_spec X m

/-- Compute the right lineator on the changed pairing. -/
theorem precompose_right (m : M') (n : N') (Y : E) :
    ((A.precompose J L).rightIso m n Y).hom =
      (A.rightIso (Fm m) (Gn n) Y).hom ≫ (B.second (Fm m)).map (μₗ U (mop Y) n) :=
  (A.pull_right J L m).choose_spec n Y

variable {F : Center C ⥤ Center D} {G : Center D ⥤ Center E} [F.Monoidal] [G.Monoidal]
    {e : CentralTranslationComparison M (F ⋙ CenterOpposite.functor D)}
    {d : CentralTranslationComparison N (G ⋙ CenterOpposite.functor E)}
    {e' : CentralTranslationComparison M' (F ⋙ CenterOpposite.functor D)}
    {d' : CentralTranslationComparison N' (G ⋙ CenterOpposite.functor E)}

/-- The comparison of central translations commutes with changing both
inputs by functors preserving the respective crossings. -/
theorem centralIso_precompose (hJ : e'.PreservedBy e J) (hL : d'.PreservedBy d L)
    (Z : Center C) (m : M') (n : N') :
    ((A.precompose J L).centralIso e' d' Z m n).hom =
      (A.centralIso e d Z (Fm m) (Gn n)).hom := by
  let x := (F.obj Z).1
  let y := (G.obj (F.obj Z)).1
  have q : μₗ T Z.1 m ≫ (T).map (e'.iso Z m).hom ≫ δₗ T (mop x) m =
      (e.iso Z (Fm m)).hom := by
    erw [← Category.assoc, hJ, Category.assoc, μₗ_comp_δₗ, Category.comp_id]
  apply (cancel_mono ((A.precompose J L).rightIso m n y).hom).mp
  rw [centralIso_right, precompose_left, precompose_right, precompose_contract,
    Category.assoc, B.first_contract, A.centralIso_right_assoc, B.contract_second]
  erw [q, hL]
  rfl


variable {Q : Type*} [Category* Q] [MonoidalLeftAction C Q] [MonoidalRightAction E Q]
    [BimoduleCategory C E Q] {H : Center C ⥤ Center E} [H.Monoidal]
    {f : CentralTranslationComparison P (H ⋙ CenterOpposite.functor E)}
    {f' : CentralTranslationComparison Q (H ⋙ CenterOpposite.functor E)}
    {K : BimoduleFunctor C E P Q}
local notation "obj" m:max n:max => B.toFunctor.obj (m,n)

/-- A map of transported labels realizing a product comparison continues
to realize it after postcomposition by a functor preserving that comparison. -/
theorem centralIso_postcompose_map (hK : f.PreservedBy f' K)
    (Z : Center C) (m : M) (n : N) (u : G.obj (F.obj Z) ⟶ H.obj Z)
    (h : (A.centralIso e d Z m n).hom ≫ (obj m n) ⊴ᵣ u.f = (f.iso Z (obj m n)).hom) :
    ((A.postcompose K).centralIso e d Z m n).hom ≫ K.toFunctor.obj (obj m n) ⊴ᵣ u.f =
      (f'.iso Z (K.toFunctor.obj (obj m n))).hom := by
  apply (cancel_mono (μₗ K.toFunctor (mop (H.obj Z).1) (obj m n))).mp
  have t := μₗ_naturality_left K.toFunctor u.f.mop (obj m n)
  erw [Category.assoc, t, ← Category.assoc, centralIso_postcompose, Category.assoc,
    ← K.toFunctor.map_comp, h, hK]
  rfl

end CatLib.BalancedBifunctor.OuterActions
