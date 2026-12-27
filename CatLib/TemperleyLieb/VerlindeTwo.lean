/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:23:44 +08:00
-/
module

public import CatLib.TemperleyLieb.SlTwoRealization
public import CatLib.Models.GradedVec.Reindex
public import CatLib.Models.VerlindeTwo.QuantumQuotient
public import CatLib.Models.VerlindeTwo.ThreePoint

/-! # Temperley–Lieb summands in the level-two quantum trace quotient

The three Jones–Wenzl lines correspond to the images of the vacuum, spin
and vector modules. The tensor comparison is an isomorphism on objects.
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

def reducedTwo_pair (a b : SlTwo.Weight 2) :
    (reducedTwo hq).obj ((Q).obj (karoubiTensor (P a.val) (P b.val))) ≅
      (quantumRecoupling hq).simpleLine (labelTwo a) ⊗
      (quantumRecoupling hq).simpleLine (labelTwo b) := by
  apply GradedVec.isoOfFiberFinrankEq
  intro i
  let T := (quantumRecoupling hq).simpleLine (labelTwo a) ⊗
    (quantumRecoupling hq).simpleLine (labelTwo b)
  refine (tensor_finrank 2 (by decide) a b (labelTwo.symm i)).trans ?_
  rw [fusionTwo, Equiv.apply_symm_apply]
  exact ((FusionMultiplicity.homFromLine i T).finrank_eq.symm.trans
    (((TambaraYamagami.rules (ZMod 2)).line_multiplicity (k := ℂ) _ _ _).trans
      (TambaraYamagami.slots_card _ _ _))).symm

theorem reducedTwo_tensor (U V : Idempotents.Karoubi (TLCat ℂ δ)) :
    let F := reducedTwo hq
    Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
      F.obj ((Q).obj U) ⊗ F.obj ((Q).obj V)) := by
  refine tensorComparison 2 (reducedTwo hq) tensorLeft tensorRight
    (fun _ _ => rfl) (fun a b => ?_) U V
  exact ⟨reducedTwo_pair hq a b ≪≫ ((reducedTwo_line hq a).symm ⊗ᵢ (reducedTwo_line hq b).symm)⟩

/-- Realization in the quantum trace quotient at a primitive eighth root. -/
abbrev verlindeTwoFunctor : C ⥤ Summand.Quotient hq :=
  reducedTwo hq ⋙ (Summand.comparison hq).inverse

def verlindeTwoFullyFaithful : (verlindeTwoFunctor hq).FullyFaithful :=
  ((slTwoFullyFaithful 2).comp
    (GradedVec.reindex labelTwo.symm).fullyFaithfulFunctor).comp
      (Summand.comparison hq).fullyFaithfulInverse

/-- Each Jones–Wenzl generator goes to the module of the same highest weight. -/
def verlindeTwoGenerator (a : Weight) :
    (verlindeTwoFunctor hq).obj ((Q).obj (P (highest a))) ≅ Summand.V hq a := by
  let e := reducedTwo_line hq (highestEquiv a)
  rw [labelTwo, Equiv.trans_apply, Equiv.symm_apply_apply] at e
  exact (Summand.comparison hq).inverse.mapIso (e ≪≫ (Summand.coordinates hq a).symm) ≪≫
    (Summand.comparison hq).unitIso.symm.app _

theorem verlindeTwoTensor (U V : Idempotents.Karoubi (TLCat ℂ δ)) :
    let F := verlindeTwoFunctor hq
    Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
      F.obj ((Q).obj U) ⊗ F.obj ((Q).obj V)) :=
  ⟨(Summand.comparison hq).inverse.mapIso (reducedTwo_tensor hq U V).some ≪≫
    (Functor.Monoidal.μIso (Summand.comparison hq).inverse _ _).symm⟩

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
