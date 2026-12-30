/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:52:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.Models.FiniteGroupRepresentations.BraidedRestriction
public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.TensorCategory.Tannaka.Reconstruction

/-! # Recognizing the finite group of a Tannakian subcategory

Recognition uses only the braiding of the subcategory and its dimension.
It applies both to transparent subcategories and to central lifts in the
Drinfeld center of a category without a chosen braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory ClosedSimpleClasses FiniteGroupRepresentations
open scoped Classical
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

universe w v u
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (G : Type w) [Group G] (prime : (Nat.card G).Prime)
    (S : ClosedSimpleClasses k C)
    (tan : S.Tannakian) (mass : S.fpDim = Nat.card G)

/-- The finite group reconstructed from the symmetric subcategory is
isomorphic to the chosen group. The dimension fixes its order. -/
def Recognizes : Prop :=
  ∀ (L : Type w) [Group L] [Finite L], Nat.card L = Nat.card G →
    LinearBraidedEquivalence k S.Category (FDRep k L) → Nonempty (L ≃* G)

omit [IsAlgClosed k] [CharZero k] [Fintype (SimpleClass C)] in
include prime in
theorem recognizes_prime : Recognizes G S := by
  intro L group finite card E
  let : Fact (Nat.card G).Prime := ⟨prime⟩
  exact ⟨mulEquivOfPrimeCardEq card rfl⟩

include tan mass in
/-- Identify the actual symmetric subcategory with a prescribed representation category. -/
theorem representation_of_recognition (recog : Recognizes G S) :
    Nonempty (LinearBraidedEquivalence k (FDRep k G) S.Category) := by
  let := S.inheritedSymmetry tan.1
  obtain ⟨L,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k S.Category).mp
    ((S.tannakian_iff tan.1).mp tan)
  let : NeZero (Nat.card L : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k L
  have card : Nat.card L = Nat.card G := by
    have eq := (fusionGlobalFPDim_equivalence k E.equiv).trans
      (FiniteGroupRepresentations.globalFPDim k L)
    exact_mod_cast eq.symm.trans mass
  obtain ⟨f⟩ := recog L card E
  exact ⟨(braidedRestriction k f).trans E.symm⟩

end CatLib.Deequivariantization
