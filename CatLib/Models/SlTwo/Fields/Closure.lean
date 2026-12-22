/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:26:27 +08:00
-/
module

public import CatLib.Models.SlTwo.SU2
public import CatLib.FusionCategory.Grading.DimensionFields

/-! # Dimension fields and the truncated Clebsch–Gordan rule -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {k : ℕ}

namespace Field
variable {K : IntermediateField ℚ ℂ}

theorem channel {a b c : Weight k} (h : fusion k a b c = 1)
    (u : (qdim k a : ℂ) ∈ K) (v : (qdim k b : ℂ) ∈ K) : (qdim k c : ℂ) ∈ K := by
  let := SimpleClass.fintype ℂ (SU2 k)
  let D := dimensionSubcategory (C := SU2 k) ℂ K
  have e (i : Weight k) : D.property (SU2.line k i) ↔ (qdim k i : ℂ) ∈ K := by
    unfold D
    rw [dimensionSubcategory_iff,SU2.line_fpDim]
  have m : D.property (SU2.line k a ⊗ SU2.line k b) :=
    ObjectProperty.prop_tensor ((e a).mpr u) ((e b).mpr v)
  have p := (SU2.multiplicity k a b c).trans h
  obtain ⟨f,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq p.symm)
  let := mono_of_nonzero_from_simple n
  exact (e c).mp (D.property.prop_of_mono f m)

/-- Every interior label generates label 2 in its square. -/
theorem square {a : Weight k} (lo : 0 < a.val) (hi : a.val < k)
    (h : (qdim k a : ℂ) ∈ K) : (qdim k ⟨2,by omega⟩ : ℂ) ∈ K := by
  apply channel _ h h
  simp only [fusion,fusionCoeff,Nat.even_iff]
  rw [ite_eq_left (by omega)]

theorem lower {a : Weight k} (lo : 2 ≤ a.val) (h : (qdim k a : ℂ) ∈ K)
    (t : (qdim k ⟨2,by omega⟩ : ℂ) ∈ K) : (qdim k ⟨a.val-2,by omega⟩ : ℂ) ∈ K := by
  apply channel _ h t
  simp only [fusion,fusionCoeff,Nat.even_iff]
  rw [ite_eq_left (by omega)]

theorem raise {a : Weight k} (hi : a.val+2 ≤ k) (h : (qdim k a : ℂ) ∈ K)
    (t : (qdim k ⟨2,by omega⟩ : ℂ) ∈ K) : (qdim k ⟨a.val+2,by omega⟩ : ℂ) ∈ K := by
  apply channel _ h t
  simp only [fusion,fusionCoeff,Nat.even_iff]
  rw [ite_eq_left (by omega)]

theorem even_iff {a : Weight k} (lo : 0 < a.val) (hi : a.val < k) (e : Even a.val) :
    (qdim k a : ℂ) ∈ K ↔ (qdim k ⟨2,by omega⟩ : ℂ) ∈ K := by
  refine ⟨square lo hi,fun t => ?_⟩
  have step (i : ℕ) (p : 2*i ≤ k) : (qdim k ⟨2*i,by omega⟩ : ℂ) ∈ K := by
    induction i with
    | zero => exact (show (qdim k 0 : ℂ) ∈ K by simp)
    | succ i ih => exact raise (a := ⟨2*i,by omega⟩) (by dsimp; omega) (ih (by omega)) t
  exact (show a = ⟨2*(a.val/2),by rw [Nat.even_iff] at e; omega⟩ from
    Fin.ext (by rw [Nat.even_iff] at e; dsimp; omega)).symm ▸ step _ (by rw [Nat.even_iff] at e; omega)

theorem odd_iff {a : Weight k} (hi : a.val < k) (e : Odd a.val) :
    (qdim k a : ℂ) ∈ K ↔ (qdim k ⟨1,by have := Nat.odd_iff.mp e; omega⟩ : ℂ) ∈ K := by
  obtain ⟨i,p⟩ := e
  have q : a = ⟨2*i+1,by omega⟩ := Fin.ext p
  have hk : 1 < k := by omega
  have step (i : ℕ) (l : 2*i+1 < k) :
      (qdim k ⟨2*i+1,by omega⟩ : ℂ) ∈ K ↔ (qdim k ⟨1,by omega⟩ : ℂ) ∈ K := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have u : 2*i+1 < k := by omega
      have t := ih u
      constructor
      · intro h
        have v := lower (a := ⟨2*(i+1)+1,by omega⟩) (by dsimp; omega) h
          (square (by dsimp; omega) l h)
        simp only [show 2*(i+1)+1-2 = 2*i+1 by omega] at v
        exact t.mp v
      · intro h
        have v := raise (a := ⟨2*i+1,by omega⟩) (by dsimp; omega) (t.mpr h)
          (square (by dsimp; decide) (by dsimp; omega) h)
        simp only [show 2*i+1+2 = 2*(i+1)+1 by omega] at v
        exact v
  exact (iff_of_eq (congrArg (fun j => (qdim k j : ℂ) ∈ K) q)).trans (step i (by omega))

end Field
end CatLib.SlTwo