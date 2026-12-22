/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:40:38 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Sector
public import CatLib.FusionCategory.Braid.Metaplectic
public import CatLib.Modular.MugerCriterion

/-! # Selecting a principal link block in the quantum model -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Metaplectic
open CategoryTheory DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {t : DynkinType} {k m : ℕ}
local notation "L" => Weight t k
local notation "O" => Weight.vacuum t k
local notation "χ" => characterBasis t k

theorem integral_square (d : ℕ) (a : L) (dim : a.qdim = Real.sqrt d)
    (h : IsIntegralFusion (C := W t k) ℂ) : IsSquare d := by
  obtain ⟨n,e⟩ := h ((quantumModel t k).labels a).rep
  rw [quantumModel_fpDim,dim] at e
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  rw [e,pow_two] at sq
  exact Int.isSquare_natCast_iff.mp ⟨n,by exact_mod_cast sq.symm⟩

theorem field_square {d : ℕ} (u : IsSquare d) :
    IntermediateField.adjoin ℚ ({(Real.sqrt d : ℂ)} : Set ℂ) = ⊥ := by
  obtain ⟨r,e⟩ := u
  apply bot_unique
  apply IntermediateField.adjoin_simple_le_iff.mpr
  rw [e,← sq,Nat.cast_pow,Real.sqrt_sq (by positivity),Complex.ofReal_natCast]
  exact IntermediateField.natCast_mem _ _

namespace Spectrum
variable {v : Weight t k} {γ : ℕ → Weight t k} {p : Chain v γ m} {b : ℕ}
variable {a d s N : ℕ}

def multiples (pos : 0 < s) (lim : s * d ≤ m) : Fin d ↪ Fin m where
  toFun i := ⟨s*(i.val+1)-1,by
    have : s * (i.val+1) ≤ m := (Nat.mul_le_mul_left s i.isLt).trans lim
    have h : 0 < s * (i.val+1) := Nat.mul_pos pos (by omega)
    omega⟩
  inj' := by
    intro i j e
    have u := congrArg Fin.val e
    change s*(i.val+1)-1 = s*(j.val+1)-1 at u
    have r : 0 < s * (i.val+1) := Nat.mul_pos pos (by omega)
    have q : 0 < s * (j.val+1) := Nat.mul_pos pos (by omega)
    have l : s*(i.val+1) = s*(j.val+1) := by omega
    exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left pos l))

def table (w : Spectrum p b) (f : Fin a ↪ Fin b) (pos : 0 < s) (lim : s*d ≤ m)
    (total : fusionGlobalFPDim (C := W t k) ℂ = 4 * N)
    (upper : ∀ i j, link (w.points (f i)) (w.points (f j)) = 1)
    (mixed : ∀ i j, 1 ≤ j → j ≤ m → s ∣ j → link (w.points (f i)) (γ j) = 2)
    (lower : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
      link (γ i) (γ j) = 4 * (Real.cos (2 * i * j * Real.pi / N) : ℂ)) :
    CatLib.Metaplectic.Table (W t k) N a d s := by
  let g := multiples pos lim
  let r := ((f.sumMap g).trans w.rows).trans (quantumModel t k).labels.toEmbedding
  have right (j : Fin d) : r (.inr j) = (quantumModel t k).labels (γ (s*(j.val+1))) := by
    change (quantumModel t k).labels (γ (s*(j.val+1)-1+1)) = _
    rw [Nat.sub_add_cancel (Nat.mul_pos pos (by omega))]
  have lo (j : Fin d) : 1 ≤ s*(j.val+1) := Nat.mul_pos pos (by omega)
  have hi (j : Fin d) : s*(j.val+1) ≤ m := (Nat.mul_le_mul_left s j.isLt).trans lim
  refine ⟨_,quantumModel_positive t k,
    (RibbonCategory.ribbon (C := W t k)).isModular_iff_isMugerNondegenerate.mp
      (quantumModel t k).modular.modular,total,r,?_,?_,upper,?_,?_⟩
  · intro i
    change fusionFPDim ℂ ((quantumModel t k).labels (w.points (f i))).rep = _
    rw [quantumModel_fpDim,w.dim]
  · intro j
    rw [right,quantumModel_fpDim,p.dimension _ (lo j) (hi j)]
  · intro i j
    rw [right]
    exact mixed i _ (lo j) (hi j) (dvd_mul_right _ _)
  intro i j
  rw [right,right]
  simpa only [link,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using lower _ _ (lo i) (hi i) (lo j) (hi j)

end Spectrum
end CatLib.WZW.Metaplectic
