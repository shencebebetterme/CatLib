/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:37:20 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.SimpleTwist
public import CatLib.TensorCategory.Ribbon.Vafa.Channels
public import CatLib.CategoryTheory.Semisimple.ScalarIso
import CatLib.CategoryTheory.Monoidal.ScalarTensor
import CatLib.TensorCategory.Ribbon.ScalarChannels
public import CatLib.TensorCategory.Ribbon.ScalarDual
import CatLib.TensorCategory.Ribbon.RibbonStructures

/-! # Reconstructing a balancing and a ribbon structure from simple scalars

The monodromy on each entire multiplicity space must be scalar, with
scalar prescribed by the three labels. This condition alone recovers a
balancing. Equality of the scalars at dual labels recovers a ribbon
structure. The construction from scalars works over any field.
Recovering scalars from a given structure uses algebraic closure.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [IsFusionCategory k C] [BraidedCategory C]
    (τ : SimpleClass C → kˣ)

namespace BraidingTwist

/-- On every channel the monodromy acts by the specified ratio. -/
def MatchesMonodromy : Prop :=
  ∀ (i j l : SimpleClass C) (f : l.rep ⟶ i.rep ⊗ j.rep),
    f ≫ (doubleBraiding i.rep j.rep).hom =
      ((τ l / (τ i * τ j) : kˣ) : k) • f

omit [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] in
/-- It suffices to test one basis of each fusion space. Its size is
the fusion multiplicity, including zero for an absent channel. -/
theorem matchesMonodromy_iff_basis
    {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
    (b : ∀ i j l, Module.Basis (ι i j l) k (l.rep ⟶ i.rep ⊗ j.rep)) :
    MatchesMonodromy τ ↔ ∀ i j l (n : ι i j l),
      b i j l n ≫ (doubleBraiding i.rep j.rep).hom =
        ((τ l / (τ i * τ j) : kˣ) : k) • b i j l n := by
  refine ⟨fun h i j l n => h i j l _, fun h i j l f => ?_⟩
  rw [← (b i j l).linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum,
    Preadditive.sum_comp, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => by
    rw [Linear.smul_comp, h]
    exact smul_comm _ _ _

omit [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] in
/-- Test balancing directly on chosen labelled simples and a basis of their
multiplicity spaces, independently of the representatives of simple classes. -/
theorem matchesMonodromy_iff_labels {I : Type*} (e : I ≃ SimpleClass C) (V : I → C)
    (u : ∀ i, (e i).rep ≅ V i) (θ : I → kˣ) {ι : I → I → I → Type*}
    (b : ∀ i j l, Module.Basis (ι i j l) k (V l ⟶ V i ⊗ V j)) :
    MatchesMonodromy (θ ∘ e.symm) ↔ ∀ i j l (n : ι i j l),
      b i j l n ≫ (doubleBraiding (V i) (V j)).hom =
        ((θ l / (θ i * θ j) : kˣ) : k) • b i j l n := by
  let U (i : SimpleClass C) : i.rep ≅ V (e.symm i) :=
    eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply i).symm) ≪≫ u _
  let E (i j l : SimpleClass C) := Linear.homCongr k (U l) (U i ⊗ᵢ U j)
  let B (i j l : SimpleClass C) := (b (e.symm i) (e.symm j) (e.symm l)).map (E i j l).symm
  rw [matchesMonodromy_iff_basis _ B]
  refine e.symm.forall_congr fun i => e.symm.forall_congr fun j =>
    e.symm.forall_congr fun l => forall_congr' fun n => ?_
  have h (f : l.rep ⟶ i.rep ⊗ j.rep) :
      E i j l (f ≫ (doubleBraiding i.rep j.rep).hom) =
        E i j l f ≫ (doubleBraiding (V (e.symm i)) (V (e.symm j))).hom := by
    simp [E, Linear.homCongr_apply, doubleBraiding]
  rw [← (E i j l).injective.eq_iff, h, map_smul]
  simp only [B, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Function.comp_apply]

local notation "ss" => IsMultifusionCategory.semisimple (k := k) (C := C)

theorem isTwist_of_channels (m : MatchesMonodromy τ) :
    TensorCategory.IsTwist (isoOfScalars k ss τ) := by
  apply TensorCategory.isTwist_of_simple_pairs ss
  intro i j
  apply Semisimple.map_ext_simple (𝟭 C) (ss (i.rep ⊗ j.rep))
  intro l f
  rw [(isoOfScalars k ss τ).hom.naturality f]
  change (isoOfScalars k ss τ).hom.app l.rep ≫ f = f ≫ _ ≫ _
  rw [isoOfScalars_app, isoOfScalars_app, isoOfScalars_app, tensor_scalars,
    ← Category.assoc, m i j l f]
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id, smul_smul, ← Units.val_mul, ← Units.val_mul, mul_comm (τ i * τ j), div_mul_cancel]

/-- The balancing reconstructed from the prescribed channel ratios. -/
def ofChannels (m : MatchesMonodromy τ) : BraidingTwist C :=
  ⟨isoOfScalars k ss τ, isTwist_of_channels τ m⟩

/-- Prescribed scalar actions determine the monodromy without any Schur
hypothesis on the field or the endomorphism algebras. -/
theorem matchesMonodromy_of_scalars (r : BraidingTwist C)
    (h : ∀ i : SimpleClass C, r.θ.hom.app i.rep = (τ i : k) • 𝟙 i.rep) :
    MatchesMonodromy τ :=
  fun i j l f => r.channel_of_scalars (h i) (h j) (h l) f

omit [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] in
/-- Two twists with equal components on simple representatives coincide. -/
theorem ext_of_simples (semisimple : ∀ X : C, IsFiniteSemisimple X) {r s : BraidingTwist C}
    (h : ∀ i : SimpleClass C, r.θ.hom.app i.rep = s.θ.hom.app i.rep) : r = s := by
  have eq : r.θ = s.θ := Iso.ext (Semisimple.additive_natTrans_ext semisimple (𝟭 C) (𝟭 C) h)
  cases r
  cases s
  congr

/-- Over an arbitrary field the channel equations characterize the unique
balancing with a prescribed scalar action on the simple objects. -/
theorem existsUnique_twist_scalars_iff :
    (∃! r : BraidingTwist C, ∀ i : SimpleClass C, r.θ.hom.app i.rep = (τ i : k) • 𝟙 i.rep) ↔
      MatchesMonodromy τ := by
  refine ⟨fun ⟨r,h,_⟩ => matchesMonodromy_of_scalars τ r h, fun m => ?_⟩
  refine ⟨ofChannels τ m, isoOfScalars_app k ss τ, fun r h => ?_⟩
  exact ext_of_simples ss fun i => (h i).trans (isoOfScalars_app k ss τ i).symm

variable [IsAlgClosed k]

theorem ofChannels_twistUnit (m : MatchesMonodromy τ) :
    Vafa.Balanced.twistUnit k (ofChannels τ m) = τ := by
  ext i
  exact smul_left_injective k (id_nonzero i.rep)
    ((balancedTwistScalar_smul_id k (ofChannels τ m) i).trans (isoOfScalars_app k ss τ i))

theorem matchesMonodromy (r : BraidingTwist C) :
    MatchesMonodromy (Vafa.Balanced.twistUnit k r) :=
  matchesMonodromy_of_scalars _ r fun i => (balancedTwistScalar_smul_id k r i).symm

theorem exists_twist_iff : (∃ r : BraidingTwist C, Vafa.Balanced.twistUnit k r = τ) ↔
    MatchesMonodromy τ := by
  refine ⟨?_, fun m => ⟨ofChannels τ m, ofChannels_twistUnit τ m⟩⟩
  rintro ⟨r,rfl⟩
  exact matchesMonodromy r

end BraidingTwist

namespace RibbonStructure
open BraidingTwist
local notation "ss" => IsMultifusionCategory.semisimple (k := k) (C := C)

/-- Dual labels have equal twists and the channel ratios are correct. -/
structure ChannelConditions : Prop where
  dual : ∀ i, τ (fusionDualClass k i) = τ i
  monodromy : MatchesMonodromy τ

/-- Reconstruct a ribbon structure without requiring a prior pivotal structure. -/
def ofChannels (m : ChannelConditions τ) : RibbonStructure C := by
  let t := BraidingTwist.ofChannels τ m.monodromy
  exact ⟨t, (t.isRibbon_iff_scalars τ (isoOfScalars_app k ss τ)).mpr m.dual⟩

/-- Scalar components of a ribbon structure obey both channel conditions. -/
theorem channelConditions_of_scalars (r : RibbonStructure C)
    (h : ∀ i : SimpleClass C, r.θ.hom.app i.rep = (τ i : k) • 𝟙 i.rep) :
    ChannelConditions τ :=
  ⟨(r.toBraidingTwist.isRibbon_iff_scalars τ h).mp r.ribbon,
    BraidingTwist.matchesMonodromy_of_scalars τ r.toBraidingTwist h⟩

/-- Giving a scalar twist family on the simples over any field determines
a unique ribbon structure precisely when both channel conditions hold. -/
theorem existsUnique_ribbon_scalars_iff :
    (∃! r : RibbonStructure C, ∀ i : SimpleClass C, r.θ.hom.app i.rep = (τ i : k) • 𝟙 i.rep) ↔
      ChannelConditions τ := by
  constructor
  · rintro ⟨r,h,_⟩
    exact channelConditions_of_scalars τ r h
  intro m
  refine ⟨ofChannels τ m, isoOfScalars_app k ss τ, fun r h => ?_⟩
  apply ext_twist
  exact congrArg BraidingTwist.θ
    ((existsUnique_twist_scalars_iff τ).mpr m.monodromy |>.unique
      (y₁ := r.toBraidingTwist) (y₂ := (ofChannels τ m).toBraidingTwist) h (isoOfScalars_app k ss τ))

variable [IsAlgClosed k]

theorem ofChannels_twistUnit (m : ChannelConditions τ) :
    Vafa.twistUnit k (ofChannels τ m) = τ :=
  BraidingTwist.ofChannels_twistUnit τ m.monodromy

theorem channelConditions (r : RibbonStructure C) :
    ChannelConditions (Vafa.twistUnit k r) :=
  channelConditions_of_scalars _ r fun i => (twistScalar_smul_id k r i).symm

theorem exists_ribbon_iff : (∃ r : RibbonStructure C, Vafa.twistUnit k r = τ) ↔
    ChannelConditions τ := by
  refine ⟨?_, fun m => ⟨ofChannels τ m, ofChannels_twistUnit τ m⟩⟩
  rintro ⟨r,rfl⟩
  exact channelConditions r

end RibbonStructure
end CatLib
