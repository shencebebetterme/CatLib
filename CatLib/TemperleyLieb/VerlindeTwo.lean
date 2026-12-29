/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:23:44 +08:00
-/
module

public import CatLib.TemperleyLieb.Juxtaposition
public import CatLib.Models.GradedVec.Reindex
public import CatLib.Models.VerlindeTwo.TiltingMonoidal

/-! # Temperley–Lieb summands in the level-two quantum trace quotient

The three Jones–Wenzl lines correspond to the images of the vacuum, spin
and vector modules. The comparison factors through the fundamental tilting
quotient at level two. Its composition with the recoupling functor agrees
naturally with regrading by highest weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.TemperleyLieb
open CategoryTheory MonoidalCategory VerlindeTwo
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "I" => TambaraYamagami.Label (ZMod 2)
local notation "δ" => loopValue 2
local notation "C" => CategoryTheory.Quotient (karoubiNegligibleRel ℂ δ)
local notation "Q" => Quotient.functor (karoubiNegligibleRel ℂ δ)
local notation "P" a:max => jwKaroubi ℂ δ a

/-- Regrade the alcove by the highest weights of the three Weyl modules. -/
def labelTwo : SlTwo.Weight 2 ≃ I := highestEquiv.symm.trans Summand.weights

theorem fusionTwo (a b c : SlTwo.Weight 2) :
    SlTwo.fusion 2 a b c = TambaraYamagami.fusion (labelTwo a) (labelTwo b) (labelTwo c) := by
  obtain ⟨a,rfl⟩ := highestEquiv.surjective a
  obtain ⟨b,rfl⟩ := highestEquiv.surjective b
  obtain ⟨c,rfl⟩ := highestEquiv.surjective c
  simp only [channel_rank, channel_iff, labelTwo, Equiv.trans_apply, Equiv.symm_apply_apply]
  change _ = TambaraYamagami.fusion (label a) (label b) (label c)
  split
  · exact (TambaraYamagami.fusion_eq_one_of_ne_zero ‹_›).symm
  · simp_all

variable {q : ℂ} (hq : IsPrimitiveRoot q 8)

def reducedTwo : C ⥤ Reduced hq := slTwoFunctor 2 ⋙ (GradedVec.reindex labelTwo.symm).functor

instance : (reducedTwo hq).Additive where
  map_add := fun {_ _ f g} => by
    change (GradedVec.reindex labelTwo.symm).functor.map ((slTwoFunctor 2).map (f + g)) = _
    rw [Functor.map_add]
    rfl
instance : (reducedTwo hq).Linear ℂ := inferInstanceAs
  ((slTwoFunctor 2 ⋙ (GradedVec.reindex (k := ℂ) labelTwo.symm).functor).Linear ℂ)

def reducedTwo_line (a : SlTwo.Weight 2) :
    (reducedTwo hq).obj ((Q).obj (P a.val)) ≅ (quantumRecoupling hq).simpleLine (labelTwo a) := by
  refine (GradedVec.reindex labelTwo.symm).functor.mapIso (lineIso 2 a) ≪≫ ?_
  apply GradedVec.isoLineOfFinrank
  intro i
  exact (GradedVec.line_finrank ℂ a (labelTwo.symm i)).trans (by simp only [Equiv.eq_symm_apply])

local notation "h₂" => levelTwoRoot hq
local notation "E" => tiltingQuotientEquivalence hq
local notation "R" => Summand.comparison hq
local instance : TensorStable (QuantumSL2.Tilting.qtrace (parameter hq)).relation :=
  QuantumSL2.Weyl.tensorStable h₂

/-- Specialize the general Jones–Wenzl realization and change the generating
family from the fundamental module to all three alcove modules. -/
abbrev verlindeTwoFunctor : C ⥤ Summand.Quotient hq :=
  tiltingFunctor h₂ ⋙ (E).inverse

def verlindeTwoFullyFaithful : (verlindeTwoFunctor hq).FullyFaithful :=
  (tiltingFullyFaithful h₂).comp (E).fullyFaithfulInverse

def verlindeTwoGenerator (a : Weight) :
    (verlindeTwoFunctor hq).obj ((Q).obj (P (highest a))) ≅ Summand.V hq a :=
  (E).inverse.mapIso (tiltingIso h₂ (highestEquiv a) ≪≫ (tiltingSimpleIso hq a).symm) ≪≫
    (E).unitIso.symm.app _

def verlindeTwoUnitIso : 𝟙_ (Summand.Quotient hq) ≅ (verlindeTwoFunctor hq).obj (𝟙_ (C)) :=
  Functor.Monoidal.εIso (E).inverse ≪≫ (E).inverse.mapIso (tiltingUnitIso h₂)

def verlindeTwoTensorIso :
    curriedTensorPre (verlindeTwoFunctor hq) ≅ curriedTensorPost (verlindeTwoFunctor hq) :=
  (jwGenerators 2).tensorComparison (verlindeTwoFunctor hq) fun a b =>
    Functor.Monoidal.μIso (E).inverse _ _ ≪≫
      (E).inverse.mapIso (((tiltingTensorIso h₂ (by decide)).app _).app _)

theorem verlindeTwoTensor (U V : Idempotents.Karoubi (TLCat ℂ δ)) :
    let F := verlindeTwoFunctor hq
    Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
      F.obj ((Q).obj U) ⊗ F.obj ((Q).obj V)) :=
  ⟨(((verlindeTwoTensorIso hq).app ((Q).obj U)).app ((Q).obj V)).symm⟩

/-- The original regrading and realization through the tilting quotient
coincide on every object and morphism up to natural isomorphism. -/
def reducedTwoComparison : reducedTwo hq ≅ verlindeTwoFunctor hq ⋙ (R).functor := by
  refine (jwGenerators 2).extendIso _ _ fun i => ?_
  let a := highestEquiv.symm i
  rw [show i = highestEquiv a from (highestEquiv.apply_symm_apply i).symm]
  have e := reducedTwo_line hq (highestEquiv a)
  rw [labelTwo, Equiv.trans_apply, Equiv.symm_apply_apply] at e
  exact e ≪≫ (Summand.coordinates hq a).symm ≪≫
    (R).functor.mapIso (verlindeTwoGenerator hq a).symm

theorem reducedTwo_tensor (U V : Idempotents.Karoubi (TLCat ℂ δ)) :
    let F := reducedTwo hq
    Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
      F.obj ((Q).obj U) ⊗ F.obj ((Q).obj V)) :=
  let e := reducedTwoComparison hq
  ⟨e.app _ ≪≫ (R).functor.mapIso (verlindeTwoTensor hq U V).some ≪≫
    (Functor.Monoidal.μIso (R).functor _ _).symm ≪≫ (e.symm.app _ ⊗ᵢ e.symm.app _)⟩

def reducedTwo_pair (a b : SlTwo.Weight 2) :
    (reducedTwo hq).obj ((Q).obj (karoubiTensor (P a.val) (P b.val))) ≅
      (quantumRecoupling hq).simpleLine (labelTwo a) ⊗
      (quantumRecoupling hq).simpleLine (labelTwo b) :=
  (reducedTwo_tensor hq (P a.val) (P b.val)).some ≪≫
    (reducedTwo_line hq a ⊗ᵢ reducedTwo_line hq b)

/-- The quantum trace quotient comparison in terms of actual modules. -/
theorem exists_verlindeTwo_realization :
    ∃ (F : C ⥤ Summand.Quotient hq) (_ : F.Additive), F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
      (∀ a : Weight, Nonempty (F.obj ((Q).obj (P (highest a))) ≅ Summand.V hq a)) ∧
      ∀ U V : Idempotents.Karoubi (TLCat ℂ δ),
        Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
          F.obj ((Q).obj U) ⊗ F.obj ((Q).obj V)) :=
  ⟨verlindeTwoFunctor hq, inferInstance, inferInstance, (verlindeTwoFullyFaithful hq).full,
    (verlindeTwoFullyFaithful hq).faithful, fun a => ⟨verlindeTwoGenerator hq a⟩,
    verlindeTwoTensor hq⟩

end CatLib.TemperleyLieb
