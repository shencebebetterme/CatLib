/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:31:42 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.InductionKernelTest
public import CatLib.Models.GradedVec.Twist.InnerTransport
public import CatLib.FusionCategory.Center.InductionClasses

/-! # Kernel of induction for untwisted graded vector spaces -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {G : Type} [Group G] [Fintype G]
local notation "h₀" => trivialTwist ℂ G
local notation "V" => Untwisted ℂ G
local notation "Z" => Center (Untwisted ℂ G)
open Functor.LaxMonoidal ScalarCocycle
variable (p q : MulAut G) (j l : scalarCocycles G ℂˣ)
open RegularTransport
local notation "U" => Center.forget (Untwisted ℂ G)
open FusionCenter
attribute [local instance] centerRigid

/-- A pullback and a two-cocycle give a braided class in the center. -/
def inductionClass (p : MulAut G) (j : scalarCocycles G ℂˣ) :
    BraidedAutEquivClass ℂ Z := induce ℂ (scalarAuto p j)

theorem inductionClass_congr (h : classes G ℂˣ j = classes G ℂˣ l) :
    inductionClass p j = inductionClass p l :=
  (induce_eq_iff ℂ _ _).mpr ((scalarAuto_congr p j l h).whiskerLeft (U))

theorem inductionClass_mul :
    inductionClass q l * inductionClass p j = inductionClass (p*q) (l * pull q j) := by
  unfold inductionClass
  rw [← induce_comp]
  exact (induce_eq_iff ℂ _ _).mpr ((scalarAuto_comp p q j l).whiskerLeft (U))

/-- Nikshych–Riepel 6.5. Testing the monoidal isomorphism on a single
bundle forces both inner conjugation and a scalar coboundary. -/
theorem inductionClass_eq_one_iff :
    inductionClass p j = 1 ↔ (∃ x : G, p = MulAut.conj x) ∧ classes G ℂˣ j = 1 := by
  rw [inductionClass,induce_eq_one_iff]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h.symm
    exact KernelTest.necessary p j i
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact (innerTransport x).symm.trans ((scalarAuto_congr _ 1 j
      ((map_one (classes G ℂˣ)).trans h.symm)).whiskerLeft (U))

end CatLib.TwistedGradedVec
