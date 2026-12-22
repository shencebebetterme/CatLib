/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:53:53 +08:00
-/
module

public import CatLib.Models.WZW.Fields.Dimension
public import CatLib.TensorCategory.Exactness.TensorImages

/-! # Passing dimension field bounds to fusion summands -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {t : DynkinType} {k : ℕ} (K L : IntermediateField ℚ ℂ)

def Bounds (a : Weight t k) := (a.qdim : ℂ)^2 ∈ K ∧ (a.qdim : ℂ) ∈ L

theorem Bounds.summand {x a b : Weight t k} (p : t.verlinde k x a b = 1)
    (hx : Bounds K L x) (ha : Bounds K L a) : Bounds K L b := by
  let := SimpleClass.fintype ℂ (W t k)
  let M := quantumModel t k
  let A := dimensionSubcategory (C := W t k) ℂ K
  let D := dimensionSubcategory (C := W t k) ℂ L
  let X := M.line x ⊗ M.line a
  have e := quantumModel_verlinde_finrank t k x a b
  dsimp only at e
  rw [p] at e
  have h : Module.finrank ℂ (M.line b ⟶ X) = 1 := by exact_mod_cast e.symm
  have m : A.property (X ⊗ X) := by
    unfold A X
    rw [dimensionSubcategory_iff,fusionFPDim_tensor,← sq,fusionFPDim_tensor,
      ← fusionFPDim_iso ℂ (M.repIso x),← fusionFPDim_iso ℂ (M.repIso a),
      quantumModel_fpDim,quantumModel_fpDim,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow]
    exact K.mul_mem hx.1 ha.1
  have n : D.property X := by
    unfold D X
    rw [dimensionSubcategory_iff,fusionFPDim_tensor,
      ← fusionFPDim_iso ℂ (M.repIso x),← fusionFPDim_iso ℂ (M.repIso a),
      quantumModel_fpDim,quantumModel_fpDim,Complex.ofReal_mul]
    exact L.mul_mem hx.2 ha.2
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq h.symm)
  let : Simple (M.line b) := Simple.of_iso (M.repIso b).symm
  let := mono_of_nonzero_from_simple hf
  let := MultiringCategory.mono_tensorHom ℂ f f
  have g := (dimensionSubcategory_iff ℂ K _).mp (A.property.prop_of_mono (f ⊗ₘ f) m)
  rw [fusionFPDim_tensor,← sq,← fusionFPDim_iso ℂ (M.repIso b),quantumModel_fpDim,
    Complex.ofReal_pow] at g
  have l := (dimensionSubcategory_iff ℂ L _).mp (D.property.prop_of_mono f n)
  rw [← fusionFPDim_iso ℂ (M.repIso b),quantumModel_fpDim] at l
  exact ⟨g,l⟩

theorem Bounds.fields [Fintype (SimpleClass (W t k))]
    (h : ∀ a : Weight t k, Bounds K L a) :
    (fusionBasedRingData (C := W t k) ℂ).globalFPField ≤ K ∧
    (fusionBasedRingData (C := W t k) ℂ).simpleFPField ≤ L :=
  ⟨(global_le_iff _).mpr fun a => (h a).1,(simple_le_iff _).mpr fun a => (h a).2⟩

end CatLib.WZW
