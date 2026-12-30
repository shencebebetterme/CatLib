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

variable [IsAlgClosed k]

theorem ofChannels_twistUnit (m : MatchesMonodromy τ) :
    Vafa.Balanced.twistUnit k (ofChannels τ m) = τ := by
  ext i
  exact smul_left_injective k (id_nonzero i.rep)
    ((balancedTwistScalar_smul_id k (ofChannels τ m) i).trans (isoOfScalars_app k ss τ i))

theorem matchesMonodromy (r : BraidingTwist C) :
    MatchesMonodromy (Vafa.Balanced.twistUnit k r) := by
  intro i j l f
  simpa only [SimpleClass.of_rep] using Vafa.Balanced.doubleBraiding_channel k r f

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
  refine RibbonStructure.ofTwist (isoOfScalars k ss τ) ⟨isTwist_of_channels τ m.monodromy, ?_⟩
  apply DualCompatible.of_simple (IsMultifusionCategory.semisimple (k := k))
  intro i
  have h : rightAdjointMate ((τ i : k) • 𝟙 i.rep) =
      (τ i : k) • rightAdjointMate (𝟙 i.rep) := by simp [rightAdjointMate]
  rw [isoOfScalars_app, h, rightAdjointMate_id]
  let e := fusionDualClassRepIso k i
  apply (cancel_epi e.hom).mp
  have eq := (isoOfScalars k ss τ).hom.naturality e.hom
  change e.hom ≫ _ = (isoOfScalars k ss τ).hom.app (fusionDualClass k i).rep ≫ e.hom at eq
  rw [eq, isoOfScalars_app, m.dual]
  erw [Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

variable [IsAlgClosed k]

theorem ofChannels_twistUnit (m : ChannelConditions τ) :
    Vafa.twistUnit k (ofChannels τ m) = τ :=
  BraidingTwist.ofChannels_twistUnit τ m.monodromy

theorem channelConditions (r : RibbonStructure C) :
    ChannelConditions (Vafa.twistUnit k r) :=
  ⟨Vafa.twistUnit_dual k r, r.toBraidingTwist.matchesMonodromy⟩

theorem exists_ribbon_iff : (∃ r : RibbonStructure C, Vafa.twistUnit k r = τ) ↔
    ChannelConditions τ := by
  refine ⟨?_, fun m => ⟨ofChannels τ m, ofChannels_twistUnit τ m⟩⟩
  rintro ⟨r,rfl⟩
  exact channelConditions r

end RibbonStructure
end CatLib
