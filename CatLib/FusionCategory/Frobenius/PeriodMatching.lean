/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:22:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodSupport
public import CatLib.FusionCategory.Frobenius.PeriodCoordinates
public import CatLib.FusionCategory.Frobenius.SliceSemisimple

/-! # Matching four-point classes to one homogeneous Hochschild period -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory MonObj Limits Hochschild BraidCoinvariants BraidCoinvariants.IndAlgebra
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts tensorLeft_isLeftAdjoint_ind
    tensorRight_isLeftAdjoint_ind homologyModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096


open groupCohomology Boundary Sphere
variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C) (t : BraidingTwist C)
    (c : I → ℕ) {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) {r : ℕ}
local notation "B" => total (⨁ F)
local notation "δ" => indTwist t (B ⊗ B)

/-- The map from the full fiber to chains can have a kernel. -/
structure Chart (f : Ordered r 4 →* G) where
  toChains : V →ₗ[ℂ] ChainsThree B
  degree : ∀ x, toChains x ∈ space (chainScale F p 3) c
  middle : ∀ x, toChains (σ (f (Four.zero r)) x) = toChains x ≫ twistZero B δ
  last : ∀ x, toChains (σ (f (Four.one r)) x) = toChains x ≫ twistOne B δ

variable {F p t c σ}

theorem Chart.coordinates {f : Ordered r 4 →* G} (L : Chart F p t c σ f)
    (hr : 0 < r) (N : Four.Normalization (pull (Rep.of σ.dual) f))
    (b : cocycles₁ (Rep.of σ.dual)) (ξ : LocalPeriod F p c)
    (matchPeriod : N.proj (ξ.value.comp L.toChains) = N.period (restrict b f)) :
    Coordinates B δ (ξ.extend F p).integral b f := by
  refine Four.coordinates σ f B δ hr N b _ _ L.middle L.last ?_
  have e : (ξ.extend F p).integral.comp L.toChains = ξ.value.comp L.toChains := by
    apply LinearMap.ext
    intro x
    exact congrArg ξ.value (project_fixed _ (chainScale_spans F p 3) (L.degree x))
  rw [e]
  exact matchPeriod

variable (F p t c σ) (D : Clutching (Ordered r)) {n : ℕ} (base : Ordered r n →* G)

/-- One functional per global cocycle. It can agree with each local
period up to an arbitrary change of the two endpoint primitives. -/
def Matching : Prop :=
  ∀ b : cocycles₁ (Rep.of σ.dual), ∃ ξ : LocalPeriod F p c,
    ∀ f : Ordered r 4 →* G, Slice D base f →
      ∃ L : Chart F p t c σ f, ∀ N : Four.Normalization (pull (Rep.of σ.dual) f),
        N.proj (ξ.value.comp L.toChains) = N.period (restrict b f)

theorem hasPeriods_of_matching [FiniteDimensional ℂ V] (hr : 0 < r)
    (det : Detects D base (Rep.of σ.dual))
    (ss : (pull (Rep.of σ.dual) base).ρ.IsSemisimpleRepresentation)
    (h : Matching F p t c σ D base) : HasPeriods F p t c D base (Rep.of σ.dual) := by
  intro b
  obtain ⟨ξ,hξ⟩ := h b
  refine ⟨ξ.extend F p,?_⟩
  intro f hf
  obtain ⟨L,hL⟩ := hξ f hf
  let : FiniteDimensional ℂ (Rep.of σ.dual) := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  let : FiniteDimensional ℂ (pull (Rep.of σ.dual) f) :=
    inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
  obtain ⟨N⟩ := Four.normalization _ (det.slice_semisimple ss hf)
  exact L.coordinates hr N b ξ (hL N)

end CatLib.Frobenius.ColoredBraid.Dilation
