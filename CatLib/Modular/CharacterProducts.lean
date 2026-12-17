/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:23:04 +08:00
-/
module

public import CatLib.Modular.PositiveTwist
public import CatLib.Modular.HopfSeparation
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionRing.CharacterCompleteness
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # Products of normalized Hopf-link characters

The positive ribbon identifies `dᵢ` with `FPdim(Xᵢ)`. The character product
has weights `Nₐᵦᶜ d꜀ / (dₐ dᵦ)`. This is a probability distribution on the
simple constituents of `Xₐ ⊗ Xᵦ`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C]

section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C]
local notation "L" => SimpleClass C
local notation "d" => (fun i : L => fusionFPDim k (SimpleClass.rep i))

/-- FP-weighted distribution of simple summands in a tensor product. -/
def fusionProbability (a b c : L) : ℝ :=
  (fusionMultiplicity k a.rep b.rep c.rep : ℝ) * d c / (d a * d b)

theorem fusionProbability_nonneg (a b c : L) : 0 ≤ fusionProbability k a b c :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos k c).le)
    (mul_pos (fusionFPDim_rep_pos k a) (fusionFPDim_rep_pos k b)).le

theorem fusionProbability_sum [Fintype L] (a b : L) : ∑ c, fusionProbability k a b c = 1 := by
  unfold fusionProbability fusionMultiplicity
  rw [← Finset.sum_div,← fusionFPDim_sum_simples,fusionFPDim_tensor]
  exact div_self (mul_pos (fusionFPDim_rep_pos k a) (fusionFPDim_rep_pos k b)).ne'

end Fusion

namespace FusionCenter
variable [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "v" => (fun i : L => GrothendieckRing.of (SimpleClass.rep i))
local notation "d" => ribbonSimpleDimension r

/-- The normalized pointwise product of two Hopf-link rows is a convex
combination of rows. Degenerate braidings are allowed. -/
theorem hopfLinkCharacter_convex_product (pos : PositiveRibbon r) (a b i : L) :
    hopfLinkCharacter r a (v i) * hopfLinkCharacter r b (v i) / (fusionFPDim ℂ i.rep : ℂ) =
      ∑ l, (fusionProbability ℂ a b l : ℂ) * hopfLinkCharacter r l (v i) := by
  dsimp only
  simp only [hopfLinkCharacter_simple, ribbonTrace_id_eq_ribbonSimpleDimension,
    fusionProbability, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, ← pos _]
  change r.sMatrix ℂ a i / d a * (r.sMatrix ℂ b i / d b) / d i =
    ∑ l, (fusionMultiplicity ℂ a.rep b.rep l.rep : ℂ) * d l / (d a * d b) *
      (r.sMatrix ℂ l i / d l)
  have nz (j : L) : d j ≠ 0 := ribbonSimpleDimension_ne_zero r j
  rw [sMatrix_swap r b i,div_mul_div_comm,div_div,
    sMatrix_product r i a b,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp [nz]

/-- Modularity makes the normalized-product formula available for arbitrary
ring characters, with a common family of output characters. -/
theorem modular_character_product (pos : PositiveRibbon r) (hm : r.IsModular ℂ)
    (α β : GrothendieckRing C →+* ℂ) :
    ∃ a b : L, ∀ i : L, α (v i) * β (v i) / (fusionFPDim ℂ i.rep : ℂ) =
      ∑ l, (fusionProbability ℂ a b l : ℂ) * hopfLinkCharacter r l (v i) := by
  have surj := characters_exhaustive (simpleBasis (C := C) ℂ) (hopfLinkCharacter r)
    (hopfLinkCharacter_injective_of_isModular r hm) rfl
  obtain ⟨a,rfl⟩ := surj α
  obtain ⟨b,rfl⟩ := surj β
  exact ⟨a,b,hopfLinkCharacter_convex_product r pos a b⟩

end FusionCenter
end CatLib
