/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:12:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnitRankOne
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.DualMultiplicity

/-! # The regular bimodule functor of the induced unit

The rank-one object corepresents Hom(1, F(−)). Induction represents
Hom(F(−), 1). Semisimplicity makes the two multiplicity functions equal.
This step identifies objects in the center, before forgetting the crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory InternalHochschild InternalHochschild.RegularEnvelopingAction
open scoped MonoidalLeftAction
attribute [local instance] FiniteMultitensorCategory.reverseTensor
  FusionCenter.centerRigid Abelian.hasFiniteBiproducts FiniteAbelianCategory.finite_simples
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  {E : Type*} [Category.{u} E] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  (T : DeligneTensorProduct.{u,u+1} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))
  {I : C ⥤ Center C} (adj : Center.forget C ⊣ I)

local notation "D" => DualModuleCategory E C k
local notation "R" => rankOne (unitHomFunctor h (exactAction T r)) (𝟙_ C)
local notation "J" => dualCenterEquivalence T r

/-- In the regular duality equivalence, evaluating the inverse functor
at the unit is the forgetful functor on central objects. -/
def inverseEvaluation (Z : Center C) :
    (J).inverse.obj Z ⊙ₗ (𝟙_ C) ≅ Z.1 :=
  (BimoduleFunctor.evaluateUnit C).mapIso
    ((dualBimoduleEquivalence T r).counitIso.app ((BimoduleFunctor.regularCenter C).obj Z)) ≪≫
      (BimoduleFunctor.regularCenterForgetIso C).app Z

include adj in
/-- The rank-one functor and the induced unit have equal multiplicities. -/
theorem unitRankOne_multiplicity (Z : Center C) :
    Module.finrank k (Z ⟶ (J).functor.obj (R)) =
      Module.finrank k (Z ⟶ I.obj (𝟙_ C)) := by
  let := FusionCategory.center k C
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let : (J).functor.Additive := by
    change ((dualBimoduleEquivalence T r).functor ⋙
      (BimoduleFunctor.regularCenterEquivalence C).inverse).Additive
    infer_instance
  let q := (LinearAdjunction.homEquiv k (J).toAdjunction (R) Z).symm ≪≫ₗ
    unitRankOneHom h (exactAction T r) ((J).inverse.obj Z) ≪≫ₗ
    Linear.homCongr k (Iso.refl _) (inverseEvaluation T r Z)
  rw [FusionCenter.hom_finrank_symmetric k Z, q.finrank_eq,
    FusionCenter.hom_finrank_symmetric k (𝟙_ C)]
  exact (LinearAdjunction.homEquiv k adj Z (𝟙_ C)).finrank_eq.symm

/-- The identification takes place in the center. -/
def unitRankOneCenterIso : (J).functor.obj (R) ≅ I.obj (𝟙_ C) := by
  let := FusionCategory.center k C
  let μ (s : SimpleClass (Center C)) := Module.finrank k (s.rep ⟶ I.obj (𝟙_ C))
  let a := (IsMultifusionCategory.semisimple (k := k) ((J).functor.obj (R))).isoSimpleBiproduct k μ
    (fun s => by rw [unitRankOne_multiplicity T r h adj, finrank_endomorphism_simple_eq_one k, mul_one])
  let b := (IsMultifusionCategory.semisimple (k := k) (I.obj (𝟙_ C))).isoSimpleBiproduct k μ
    (fun s => by rw [finrank_endomorphism_simple_eq_one k, mul_one])
  exact a ≪≫ b.symm

/-- In particular the identification respects both pure lineators. -/
def unitRankOneBimoduleIso :
    r.split (unitRankOne h) ≅ ((BimoduleFunctor.regularCenter C).obj (I.obj (𝟙_ C))).unmop :=
  (unmopEquiv (BimoduleFunctor C C C C)).functor.mapIso
    (((BimoduleFunctor.regularCenterEquivalence C).counitIso.app
      ((dualBimoduleEquivalence T r).functor.obj (R))).symm ≪≫
      (BimoduleFunctor.regularCenter C).mapIso (unitRankOneCenterIso T r h adj))

end CatLib.HopfBimodule
