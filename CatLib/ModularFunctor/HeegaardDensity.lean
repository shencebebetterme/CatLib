/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:42:02 +08:00
-/
module

public import CatLib.ModularFunctor.HandleRank
public import CatLib.ModularFunctor.HeegaardCoefficient
public import CatLib.LinearAlgebra.VacuumOrbit

/-! # Absolute gluing values from dense projective vacuum orbits

In every positive genus, at least two simple objects give enough room
for every absolute normalized vacuum coefficient between zero and one.
When the three-sphere scalar lies strictly between zero and one, these
intervals after normalization exhaust the nonnegative real axis.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory MonoidalCategory FusionCategory
open scoped InnerProductSpace

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (U : MonoidalUnitaryStructure C) (hU : U.IsPositiveDefinite)
local instance : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
local notation "B" => surfaceObject (C := C) ℂ
local notation "u" => handlebodyState (C := C) ℂ

/-- The transported vacua in `W`, allowing phases, approximate all states
of the same length as the genus-`g` handlebody state. -/
def DenseVacuumRays (g : ℕ) (W : Set (𝟙_ C ⟶ B g [])) : Prop :=
  letI : NormedAddCommGroup (𝟙_ C ⟶ B g []) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (U.homCore hU (𝟙_ C) (B g []))
  Metric.sphere 0 ‖u g‖ ⊆ closure {w | ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ a ∈ W, w = c • a}

variable [Nontrivial (SimpleClass C)]

/-- Density up to phases gives every absolute coefficient in the closed unit interval. -/
theorem DenseVacuumRays.interval (g : ℕ) {W : Set (𝟙_ C ⟶ B (g + 1) [])}
    (h : DenseVacuumRays U hU (g + 1) W) :
    Set.Icc (0 : ℝ) 1 ⊆ closure ((fun w => ‖U.homCoefficient (u (g+1)) w‖) '' W) := by
  let X := B (g + 1) []
  let : NormedAddCommGroup (𝟙_ C ⟶ X) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (U.homCore hU (𝟙_ C) X)
  let : InnerProductSpace ℂ (𝟙_ C ⟶ X) := InnerProductSpace.ofCore (U.homCore hU (𝟙_ C) X).toCore
  have hd : 1 < Module.finrank ℂ (𝟙_ C ⟶ X) :=
    Fintype.one_lt_card.trans_le (card_le_finrank_surfaceObject (C := C) ℂ g)
  exact interval_subset_closure_norm_coefficient hd (handlebodyState_ne_zero ℂ (g+1)) (W := W) h

/-- If gluing orbits are projectively dense from genus two onward, then
the absolute values are dense in the nonnegative reals at any positive
overall scale. -/
theorem closure_norm_heegaardValue {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (W : ∀ g, Set (𝟙_ C ⟶ B g [])) (hd : ∀ g, 2 ≤ g → DenseVacuumRays U hU g (W g))
    {c : ℝ} (hc : 0 < c) :
    closure {t | ∃ g, 2 ≤ g ∧ ∃ w ∈ W g, t = c * ‖heegaardValue U s g w‖} =
      Set.Ici (0 : ℝ) := by
  refine subset_antisymm (closure_minimal ?_ isClosed_Ici) ?_
  · rintro _ ⟨g, -, w, -, rfl⟩
    exact mul_nonneg hc.le (norm_nonneg _)
  intro t ht
  have ht' : 0 ≤ t := ht
  have hi := (one_lt_inv₀ hs).mpr hs'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / c) hi
  let b := c * s ^ (1 - ((n + 2 : ℕ) : ℤ))
  have hb : 0 < b := by unfold b; positivity
  have htb : t ≤ b := by
    rw [show b = c * (s⁻¹) ^ (n+1) by
      unfold b
      rw [show 1 - ((n + 2 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow],
      mul_comm, ← div_le_iff₀ hc]
    exact hn.le.trans (pow_le_pow_right₀ hi.le (Nat.le_succ _))
  have hh := DenseVacuumRays.interval U hU (n+1) (hd (n+2) (by omega))
    (show t / b ∈ Set.Icc 0 1 from ⟨div_nonneg ht' hb.le, div_le_one_of_le₀ htb hb.le⟩)
  rw [← mul_div_cancel₀ t hb.ne']
  refine map_mem_closure (f := fun x : ℝ => b * x) (continuous_const.mul continuous_id) hh ?_
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨n+2, by omega, w, hw, ?_⟩
  rw [heegaardValue, heegaardScalar.norm hs]
  exact mul_assoc c _ _

/-- Operator-norm density in the projective unitary group of a block, stated
using arbitrary linear representatives of the operators. -/
def ProjectivelyDenseGluings (g : ℕ) {I : Type*}
    (ρ : I → Module.End ℂ (𝟙_ C ⟶ B g [])) : Prop :=
  letI : NormedAddCommGroup (𝟙_ C ⟶ B g []) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (U.homCore hU (𝟙_ C) (B g []))
  letI : InnerProductSpace ℂ (𝟙_ C ⟶ B g []) :=
    InnerProductSpace.ofCore (U.homCore hU (𝟙_ C) (B g [])).toCore
  ∀ T : (𝟙_ C ⟶ B g []) →ₗᵢ[ℂ] (𝟙_ C ⟶ B g []), T.toContinuousLinearMap ∈
    closure {S : (𝟙_ C ⟶ B g []) →L[ℂ] (𝟙_ C ⟶ B g []) |
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ i, ∀ x, S x = c • ρ i x}

omit [Nontrivial (SimpleClass C)] in
theorem ProjectivelyDenseGluings.denseVacuumRays (g : ℕ) {I : Type*}
    {ρ : I → Module.End ℂ (𝟙_ C ⟶ B g [])} (h : ProjectivelyDenseGluings U hU g ρ) :
    DenseVacuumRays U hU g (Set.range fun i => ρ i (u g)) := by
  let : NormedAddCommGroup (𝟙_ C ⟶ B g []) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (U.homCore hU (𝟙_ C) (B g []))
  let : InnerProductSpace ℂ (𝟙_ C ⟶ B g []) :=
    InnerProductSpace.ofCore (U.homCore hU (𝟙_ C) (B g [])).toCore
  exact sphere_subset_closure_of_projective ρ h (handlebodyState_ne_zero ℂ g)

/-- Projective density of the gluing operators suffices for density of
absolute values in the full nonnegative half-line. -/
theorem closure_norm_heegaardValue_of_projective {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {I : ℕ → Type*} (ρ : ∀ g : ℕ, I g → Module.End ℂ (𝟙_ C ⟶ B g []))
    (hd : ∀ g, 2 ≤ g → ProjectivelyDenseGluings U hU g (ρ g))
    {c : ℝ} (hc : 0 < c) :
    closure {t | ∃ g, 2 ≤ g ∧ ∃ i, t = c * ‖heegaardValue U s g (ρ g i (u g))‖} =
      Set.Ici (0 : ℝ) := by
  simpa only [Set.exists_range_iff] using closure_norm_heegaardValue U hU hs hs'
    (fun g => Set.range fun i => ρ g i (u g))
    (fun g hg => (hd g hg).denseVacuumRays U hU g) hc

end CatLib.ModularFunctor
