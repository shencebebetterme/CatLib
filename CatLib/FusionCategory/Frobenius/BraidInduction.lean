/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:19:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BendSplitting
public import CatLib.FusionCategory.Frobenius.ProperCuts
public import CatLib.FusionCategory.Frobenius.SmallBraids

/-! # Semisimplicity of braid actions from the three-strand case

The induction uses only boundary detection at the twist level of the
given ribbon category. A word with an extra stationary strand has a
diagonal block on which the outer twists are trivial. Every proper
branch acts on strictly fewer packets than the original strand count.
Fixed-vector lifting on the full ordered image gives semisimplicity on
the original word, by the identification of the diagonal with conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber FusionCenter Sphere Disk.Slots Boundary Constituent External
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

namespace Disk.Slots
variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]

/-- Three strands, with arbitrary repeated object and simple output. -/
def ThreeSplitting : Prop :=
  ∀ (X S : M) [Simple S], Representation.IsSemisimpleRepresentation
    ((multiplicities X S 3).comp (endpointPerm 3).ker.subtype)

variable [Fintype (SimpleClass M)] (r : RibbonStructure M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)
local notation "N" => ribbonTwistLevel r

include r in
theorem step_of_smaller (inj : NormalizedBoundary) {n : ℕ} (hn : 4 ≤ n)
    (prev : ∀ m, m < n → ∀ X S : M, (multiplicities X S m).IsSemisimpleRepresentation)
    (w : Fin (n+1) → SimpleClass M) :
    Representation.IsSemisimpleRepresentation ((firstAction F w).comp (pureStep w)) := by
  let : FiniteDimensional ℂ (coefficients M r w) :=
    inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ (space Q w)))
  apply pureStep_semisimple M r w
  apply Cuts.fixedLift_root _ inj (ribbonTwistLevel_pos r) (by omega)
  intro a S ok lt
  apply fixedLift_of_semisimple
  refine proper_cuts Q (reverseProductTwist ℂ M r) N w (onDiagonal M r w)
    (reverseProductTwist_colors ℂ M r) (project_action M r w) ?_ (by omega) a S ok lt
  intro m hm X A
  have h := prev m (by omega)
  exact @DiskMap.product_splitting_at M M _ _ _
    (@BraidedFusionCategory.ofExisting ℂ _ M _ _ (reverseBraiding M)) m h
    (fun Y B => reverse_splitting_at Y B m (h Y B)) X A

include r in
theorem splitting_of_three (inj : NormalizedBoundary) (three : ThreeSplitting M) :
    BraidSplitting M := by
  suffices ∀ n, ∀ X S : M, (multiplicities X S n).IsSemisimpleRepresentation from
    fun X S _ n => this n X S
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X S
    by_cases small : n ≤ 2
    · exact braid_small r X S n small
    apply finite_semisimple (endpointPerm n) (endpointPerm n).ker.subtype
      (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    by_cases e : n = 3
    · subst n
      exact all_outputs X _ (fun S _ => three X S) S
    exact pure_of_step (step_of_smaller M r inj (by omega) ih) X S

include r in
theorem pure_iff_three (inj : NormalizedBoundary) : PureSplitting M ↔ ThreeSplitting M :=
  ⟨fun h X S _ => h X S 3,fun h => braid_iff_pure.mp (splitting_of_three M r inj h)⟩

end Disk.Slots

namespace External

def ModularThreeBraids : Prop :=
  ∀ (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    (r : RibbonStructure M), r.IsModular ℂ → ThreeSplitting M

theorem modularPureBraids_iff_three (inj : OrderedBoundary) :
    ModularPureBraids ↔ ModularThreeBraids := by
  constructor
  · intro h M _ _ r hr X S _
    exact h M r hr X S 3 le_rfl
  intro h M _ _ r hr X S _ n _
  let := SimpleClass.fintype ℂ M
  exact (pure_iff_three M r inj.colored).mpr (h M r hr) X S n

end External
end CatLib.Frobenius
