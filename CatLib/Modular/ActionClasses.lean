/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:12:38 +08:00
-/
module

public import CatLib.Modular.LiftFiber
public import CatLib.GroupTheory.HomLiftObstruction
public import CatLib.GroupTheory.CoprimeLift

/-! # Multiplicative lifts of a group action on modular data

This is the stage of isomorphism classes, before lifting multiplication
to coherent natural isomorphisms. A proper ideal for each permutation
guarantees pointwise lifts. Their multiplicative compatibility is a
splitting problem, with a degree-two obstruction for abelian kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u v

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C]
    {r : RibbonStructure C}

section
variable {G : Type*} [Group G] (ρ : G →* ModularDataEquiv k r r)

/-- A homomorphism to ribbon autoequivalence classes with the required labels. -/
abbrev ClassLift := HomLift.Lift (r.autoToData k) ρ

/-- The pointwise equation ideals are all proper. -/
def Pointwise := ∀ g : G, (ρ g).liftIdeal ≠ ⊤

theorem pointwise_iff : Pointwise ρ ↔ ∀ g, ρ g ∈ (r.autoToData k).range :=
  forall_congr' fun g => ((ρ g).lifts_iff_liftIdeal).symm.trans (r.mem_range_autoToData _).symm

theorem pointwise_iff_choices :
    Pointwise ρ ↔ Nonempty (HomLift.Choices (r.autoToData k) ρ) :=
  (pointwise_iff ρ).trans (HomLift.choices_iff _ _).symm

variable {ρ}

theorem pointwise_of_classLift (τ : ClassLift ρ) : Pointwise ρ :=
  (pointwise_iff_choices ρ).mpr ⟨HomLift.choicesOfLift τ⟩

/-- The pullback extension requires only pointwise liftability. -/
def actionExtension (h : Pointwise ρ) :=
  HomLift.extension ((pointwise_iff ρ).mp h)

/-- No commutativity hypothesis on the simple kernel. -/
def actionSplittingEquiv (h : Pointwise ρ) :
    (actionExtension h).Splitting ≃ ClassLift ρ :=
  HomLift.splittingEquiv ((pointwise_iff ρ).mp h)

theorem classLift_iff_splitting :
    Nonempty (ClassLift ρ) ↔ ∃ h : Pointwise ρ, Nonempty (actionExtension h).Splitting := by
  constructor
  · rintro ⟨τ⟩
    exact ⟨pointwise_of_classLift τ,(actionSplittingEquiv _).nonempty_congr.mpr ⟨τ⟩⟩
  · rintro ⟨h,a⟩
    exact (actionSplittingEquiv h).nonempty_congr.mp a

/-- A pointwise choice leads to a nonabelian kernel correction equation. -/
def correctionEquiv (s : HomLift.Choices (r.autoToData k) ρ) :
    HomLift.Corrections s ≃ ClassLift ρ :=
  HomLift.correctionEquiv s

/-- In the coprime case no multiplicative obstruction remains. -/
theorem classLift_of_coprime (h : Pointwise ρ)
    (cop : Nat.Coprime (Nat.card (BraidedAutEquivClass.simpleKernel k C)) (Nat.card G)) :
    Nonempty (ClassLift ρ) := by
  apply HomLift.nonempty_of_coprime ((pointwise_iff ρ).mp h)
  rwa [Nat.card_congr r.kerEquivSimpleKernel.toEquiv]

theorem unique_classLift (h : Pointwise ρ)
    [FaithfulSMul (BraidedAutEquivClass k C) (SimpleClass C)] :
    Nonempty (Unique (ClassLift ρ)) :=
  HomLift.unique_of_injective ((pointwise_iff ρ).mp h) r.autoToData_injective

end

variable {G : Type (max u v)} [Group G] {ρ : G →* ModularDataEquiv k r r}
    [IsMulCommutative (r.autoToData k).ker]

/-- With abelian kernel, the class of the pullback extension in degree two.
The action on the kernel is induced by conjugation in the pullback. -/
def actionObstruction₂ (h : Pointwise ρ) :=
  HomLift.obstruction₂ ((pointwise_iff ρ).mp h)

theorem actionObstruction₂_eq_zero_iff (h : Pointwise ρ) :
    actionObstruction₂ h = 0 ↔ Nonempty (ClassLift ρ) :=
  HomLift.obstruction₂_eq_zero_iff ((pointwise_iff ρ).mp h)

end CatLib.ModularDataEquiv
