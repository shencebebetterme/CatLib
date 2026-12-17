/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:37:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskStandard
public import CatLib.FusionCategory.Frobenius.DiskChambers

/-! # The high-content interval calculation on the explicit disk maps -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "T" => total (⨁ F)


open groupCohomology Boundary Sphere
variable {J' : Type*} [Fintype J'] (τ : I ≃ J') {n r : ℕ} {w : Fin n → J'}
    (t : BraidingTwist C) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)

local notation "c" => content w ∘ τ
local notation "A" => Rep.of σ.dual
local notation "f" => standard τ r (w := w)

abbrev Normalizations :=
  ∀ a b d e h, Four.Normalization (pull A (f a b d e h))

def SliceSemisimple : Prop :=
  ∀ a b d e h, (pull A (f a b d e h)).ρ.IsSemisimpleRepresentation

theorem normalizations [FiniteDimensional ℂ V] (ss : SliceSemisimple τ σ) :
    Nonempty (Normalizations τ σ) := by
  refine ⟨fun a b d e h => ?_⟩
  let : FiniteDimensional ℂ (pull A (f a b d e h)) :=
    inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  exact Classical.choice (Four.normalization _ (ss a b d e h))

variable (L : ∀ a b d e h, Entry F t (content w ∘ τ) σ (standard τ r a b d e h) a b d e)
    (hr : 0 < r) (p : PivotalStructure C)

def samples (N : Normalizations τ σ) (b' : cocycles₁ A) : FieldFour F :=
  fun a b d e => if h : Active c a b d e then
    (L a b d e h).value hr (N a b d e h) b' else 0

def Relations : Prop :=
  ∀ b' : cocycles₁ A, ∃ N : Normalizations τ σ,
    PositiveCyclic F c p (samples F τ t σ L hr N b') ∧
    PositivePentagon F p c (samples F τ t σ L hr N b')

theorem restrict_trivial (h : ∀ ξ : Period F p c,
      Hochschild.IntervalTrivial T (indTwist t (T ⊗ T)) ξ.integral)
    (ss : SliceSemisimple τ σ) (hp : Relations F τ t σ L hr p) (b' : cocycles₁ A) :
    AllSlices τ r b' := by
  obtain ⟨N,cyc,pent⟩ := hp b'
  let u := samples F τ t σ L hr N b'
  have supp : Supported F c u := fun _ _ _ _ hn => dite_eq_right hn
  have sep : SeparateZero F u := by
    intro a b d e v x y z
    by_cases ha : Active c a b d e
    · have hu : u a b d e = (L a b d e ha).value hr (N a b d e ha) b' := dite_eq_left ha
      rw [hu]
      exact (L a b d e ha).separate hr (N a b d e ha) b' (ss a b d e ha) v x y z
    · rw [supp a b d e ha]; rfl
  obtain ⟨ξ,hξ⟩ := localPeriod F p c u
    (pentagon_of_positive F p c u supp (cyclic_of_positive F c p u supp cyc) pent) sep
  apply (allSlices_iff τ r b').mpr
  intro a b d e ha
  have hd := (L a b d e ha).onDisks hr (N a b d e ha) b' u (dite_eq_left ha)
  obtain ⟨V',add,mod,ρ,embed,g₀,g₁,frames,gen,h₀,h₁,b,triv,c₀,c₁,i,hi,y,hy⟩ :=
    coordinates_of_value F t c σ p hr u ξ hξ _ b' hd
  exact along_of_interval T _ _ (h (ξ.extend F p)) b' _ ρ embed g₀ g₁ frames gen h₀ h₁ b
    triv c₀ c₁ i hi y hy

end CatLib.Frobenius.Disk
