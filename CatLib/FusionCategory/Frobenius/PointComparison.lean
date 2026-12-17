/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:58:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointExact
public import CatLib.FusionCategory.Frobenius.TraceInsertion
public import CatLib.FusionCategory.Frobenius.HighComparison

/-! # From local multiplicities to the degree-three comparison

The auxiliary complex need only resolve the relative product on
localized finite points. A splitting up to a denominator suffices.
No projectivity of the auxiliary complex or global flatness is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
  (X : C) (p : PivotalStructure C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "P" => Bimod.regular (Mon.mk (total X))
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))
local notation "φ" => Bar.mapThree (total X) (indRotation p)

attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
  bimodAbelian Rotation.trace_additive ind_resolutions homologyModule

/-- The chain-level requirements on the two-sided bar with ordinary
middle slots, for a chosen multiplicative set. -/
def LocalInsertion (S : Submonoid R) : Prop :=
  ∃ (G : ChainComplex D ℕ) (U : D) (ε : G.X 0 ⟶ U) (j : G ⟶ Bar.complex B P)
      (m : U ⟶ P),
    Epi ε ∧ j.f 0 ≫ Bar.d B P 0 = ε ≫ m ∧
    ExactAtPoints X S (G.d 1 0) ε ∧
    (∀ i, ExactAtPoints X S (G.d (i+2) (i+1)) (G.d (i+1) i)) ∧
    (∃ (s : S) (v : P ⟶ U), v ≫ m = leftScalar X P s.val) ∧
    Bar.Inserts B (indRotation p) G j

theorem local_insertion_image (S : Submonoid R) (h : LocalInsertion X p S) :
    ∃ s : S, ∀ z : thirdSpace X p, s.val • z ∈ LinearMap.range (φ).hom := by
  obtain ⟨G,U,ε,j,m,hε,hj,h₀,hs,split,ins⟩ := h
  obtain ⟨A,hA⟩ := regular_resolution X
  have ex := localExactFor_of_points X S A hA G ε h₀ hs
  obtain ⟨s,h⟩ := Bar.local_factor_image B (indRotation p)
    (fun i => ind_projective ℂ (Bar.middle B i)) (denominators X S)
    (denominators_one X S) (denominators_mul X S) (fun t => scalarPoint X t.val)
    (fun _ => rfl) A G ε ex j m hj split ins
  refine ⟨s,fun z => ?_⟩
  rw [homology_smul]
  exact h z

open ColoredBraid
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "Q" => (⨁ F)

/-- Discharge the local cycle-lifting condition from ordinary insertion
and local tests on bimodule multiplicities. -/
theorem localLifting_of_insertion
    (h : ∀ (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal], ¬ fullIdeal F ≤ m →
      LocalInsertion Q p m.primeCompl) :
    Dilation.LocalLifting F p := by
  apply (Dilation.localLifting_iff F p).mpr
  intro m hm ha z
  obtain ⟨s,hs⟩ := local_insertion_image Q p m.primeCompl (h m ha)
  exact ⟨s.val,s.property,hs z⟩

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
