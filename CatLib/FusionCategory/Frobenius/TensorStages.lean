/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:39:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PadTensors
public import CatLib.FusionCategory.Frobenius.FiniteBasis
public import CatLib.FusionCategory.Frobenius.ComplexTensors

/-! # From finite contraction tests to a simultaneous family

Choose integral bases for increasing finite lists using the full
mixed-tensor criterion. After a bounded comparison with tree bases
whose tensors specialize, a single tuple works for every operation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Filter PlacePermutation Reynolds UltraLimit
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι I : Type} [Field k] {U : Ultrafilter ι} {w : AbsoluteValue k ℝ≥0}
    {d : I → ℕ}

namespace LocalTensor
variable {S : Type} [Countable S] [IsAlgClosed k] [CharZero k]

def ContractionBounds (A : S → LocalTensor d k) (v : AbsoluteValue k ℝ≥0) :=
  ∀ s : Finset S, Contractions v (packed A s)

theorem stages (A : S → LocalTensor d k) (hw : IsNonarchimedean w)
    {l : ℕ} (hl : l.Prime) (hwl : w l < 1) (ha : ContractionBounds A w) :
    ∃ g : ℕ → GroupTuple d k, ∀ s, ∀ᶠ n in atTop, (A s).Integral w (g n) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat S
  let stage (n : ℕ) := (Finset.range n).preimage f hf.injOn
  choose a h using fun n => integral_basis hw hl hwl (ha (stage n))
  refine ⟨fun n => extendGroup (a n), fun s => ?_⟩
  filter_upwards [eventually_gt_atTop (f s)] with n hn
  exact integral_of_packed A (stage n) (a n) (h n) s (by simp [stage,hn])

theorem simultaneous (A : S → LocalTensor d ℂ) {v : AbsoluteValue ℂ ℝ≥0}
    (hv : IsNonarchimedean v) {l : ℕ} (hl : l.Prime) (hvl : v l < 1)
    (ha : ContractionBounds A v) (Z : Set ℂ) (hz : Z.Countable)
    (u : Ultrafilter ℕ) (hu : Tendsto id (u : Filter ℕ) atTop)
    (tree : ∀ g : ℕ → GroupTuple d ℂ, (∀ s, ∀ᶠ n in atTop, (A s).Integral v (g n)) →
      ∃ (t : ℕ → GroupTuple d ℂ) (T : GroupTuple d (FieldLimit u v)),
        (∀ i a b, ∃ C, ∀ᶠ n in u, v (((g n * (t n)⁻¹) i).val a b) ≤ C) ∧
        (∀ i a b, ∃ C, ∀ᶠ n in u, v (((g n * (t n)⁻¹) i).inv a b) ≤ C) ∧
        ∀ s, MatrixLimit u v (fun n => (A s).block (t n)) (((A s).map (incl u v)).block T)) :
    ∃ w : AbsoluteValue ℂ ℝ≥0, (∀ z ∈ Z, w z = v z) ∧
      IsNonarchimedean w ∧ HasSphericalCompleteness w ∧ Function.Surjective w ∧
      ∃ g : GroupTuple d ℂ, ∀ s, (A s).Integral w g := by
  obtain ⟨g,hg⟩ := stages A hv hl hvl ha
  obtain ⟨t,T,hf,hi,ht⟩ := tree g hg
  obtain ⟨G,hG⟩ := BasisLimit.exists_of_bound (g := fun n => g n * (t n)⁻¹) hf hi
  have h : 1 < v (l : ℂ)⁻¹ := by
    rw [map_inv₀, one_lt_inv₀ (v.pos (Nat.cast_ne_zero.mpr hl.ne_zero))]
    exact hvl
  exact complex_return A hu Z hz hv h (G*T)
    (fun s => (A s).transfer hG (ht s) hv (hu.eventually (hg s)))

end LocalTensor
end CatLib.Frobenius
