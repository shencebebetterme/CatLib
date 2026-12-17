/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:45:13 +08:00
-/
module

public import CatLib.Models.SlTwo.Generator
public import CatLib.Models.SlTwo.Recoupling
public import CatLib.FusionCategory.FusionChannels.Hexagon

/-! # Checking the sl₂ hexagon on the fundamental weight

For each fixed object `X`, the hexagon describes crossing `X` past `Y ⊗ Z`.
It suffices to check `Z = V₁` and all `X,Y`, since the valid final labels
are closed under fusion. At level zero the only coefficient is the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
variable {k : ℕ}

/-- An arbitrary crossing on an orthogonal level-`k` recoupling system satisfies
the full forward hexagon once it satisfies the equation with last input `1`.
This step uses neither reflection symmetry nor a prescribed crossing formula. -/
theorem hexagon_of_generator {K : Type} [Field K] (hk : 1 ≤ k)
    (A : (channels k).Recoupling K) (R : Weight k → Weight k → Weight k → K)
    (gen : A.ChannelHexagon R ⟨1, by omega⟩) (a b c d i j : Weight k) :
    ∑ l, A.F a b c d i l * R a l d * A.F b c a d l j =
      R a b i * A.F b a c d i j * R a c j :=
  induction_of_fusion_one hk gen
    (fun _ _ _ h ↦ A.channelHexagon_of_fusion (channels_symmetric k) R h) c a b d i j

/-- At level zero the triangle fixes the only `F` entry and the vacuum crossing is `1`. -/
theorem hexagon_level_zero (A : (channels 0).Recoupling ℂ) :
    A.ChannelHexagon (crossing 0) 0 := by
  intro a b d i j
  have hf : A.F 0 0 0 0 0 0 = 1 := A.triangle 0 0 0 (by decide)
  rw [Fin.eq_zero a, Fin.eq_zero b, Fin.eq_zero d, Fin.eq_zero i, Fin.eq_zero j,
    Fin.sum_univ_one]
  simp [hf]

/-- The level-`k` Casimir exchange satisfies the full forward hexagon if it
passes the fundamental-weight check whenever that weight exists. -/
theorem crossing_hexagon_of_generator (A : (channels k).Recoupling ℂ)
    (gen : ∀ hk : 1 ≤ k, A.ChannelHexagon (crossing k) ⟨1, by omega⟩)
    (a b c d i j : Weight k) :
    ∑ l, A.F a b c d i l * crossing k a l d * A.F b c a d l j =
      crossing k a b i * A.F b a c d i j * crossing k a c j := by
  by_cases hk : 1 ≤ k
  · exact hexagon_of_generator hk A (crossing k) (gen hk) a b c d i j
  · obtain rfl : k = 0 := by omega
    rw [Fin.eq_zero c]
    exact hexagon_level_zero A a b d i j

/-- Supply the single fundamental-weight hexagon for a positive-level system.
Reflection recovers the reverse orientation in the resulting `RecouplingData`. -/
def RecouplingData.ofGenerator (hk : 1 ≤ k) (A : (channels k).Recoupling ℂ)
    (reflection : ∀ a b c d x y, A.F a b c d x y = A.F c b a d y x)
    (vacuum : ∀ a, (qdim k a : ℂ) * A.F a a a a 0 0 = (-1 : ℂ) ^ a.val)
    (gen : A.ChannelHexagon (crossing k) ⟨1, by omega⟩) : RecouplingData k where
  F := A.F
  supported := A.supported
  reflection := reflection
  rows := A.rows
  triangle := A.triangle
  pentagon := A.pentagon
  hexagon := hexagon_of_generator hk A _ gen
  vacuum := vacuum

end CatLib.SlTwo
