/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:00:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RankOneClebschGordan
public import CatLib.Modular.WZW.HighestRankOneTrace

/-! # The fundamental A₁ tensor product up to the first wall

The cyclic quotient of weight `k+1` is still simple, although it is
outside the alcove. Its pivotal trace vanishes. Keeping this string
until semisimplification gives one splitting valid up to the wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.A1Step
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "A₁" => DynkinType.A 1 le_rfl
variable {k : ℕ}
local notation "D" => DynkinType.quantumDatum A₁ k

abbrev label (k n : ℕ) (hn : n ≤ k) : Weight A₁ k :=
  (Weight.equivA1 k).symm ⟨n, Nat.lt_succ_of_le hn⟩

theorem realizable (hk : 0 < k) (n : ℕ) : Realizable D (fun _ => n) := by
  have h : Realizable D (fun _ => 1) := (label k 1 hk).realizable_A
  have e : n • (fun _ : Fin 1 => (1 : ℕ)) = (fun _ => n) := by funext i; simp
  rw [← e]
  exact h.nsmul n

theorem factorial {n : ℕ} (hn : n ≤ k+1) : quantumFactorial ((D).param 0) n ≠ 0 := by
  rw [ne_eq, DynkinType.quantumFactorial_eq_zero_iff]
  have ord : (A₁).rootOrder k 0 = k+2 := by
    simp [DynkinType.rootOrder, DynkinType.d, DynkinType.lacing]
  omega

/-- The string with highest coordinate `n`, also defined at `k+1`. -/
abbrev string (hk : 0 < k) (n : ℕ) (hn : n ≤ k+1) : (A₁).WeightModules k :=
  RankOne.line D n (factorial hn) (realizable hk n)

theorem string_eq (hk : 0 < k) (n : ℕ) (hn : n ≤ k) :
    string hk n (by omega) = (label k n hn).highestModule_A1 := rfl

theorem split (hk : 0 < k) (n : ℕ) (hn : n+1 ≤ k) :
    Nonempty (string hk 1 (by omega) ⊗ string hk (n+1) (by omega) ≅
      string hk n (by omega) ⊞ string hk (n+2) (by omega)) :=
  RankOne.split D n (factorial (by omega)) (realizable hk n)
    (factorial (by omega)) (factorial (by omega)) (factorial (by omega))
    (realizable hk 1) (realizable hk _) (realizable hk _)

theorem wall_dimension (hk : 0 < k) :
    (((A₁).weightPivotal k).dim (string hk (k+1) le_rfl)).asHom.val.hom.hom (1 : ℂ) = 0 := by
  let : Fintype (string hk (k+1) le_rfl).Index := inferInstanceAs (Fintype (Fin (k+1+1)))
  rw [DynkinType.weightPivotalDim]
  change ∑ j : Fin (k+1+1), (A₁).pivotPhase k ((string hk (k+1) le_rfl).p.degree j) = 0
  simp_rw [Weight.pivotPhase_A1]
  have h := Weight.sum_weight D 0 (k+1)
  have hz := ((A₁).quantumInteger_eq_zero_iff k 0 (k+1+1)).mpr (by
    simp [DynkinType.d, DynkinType.lacing])
  rw [Nat.cast_succ] at hz
  rw [hz, show (D).param 0 = (A₁).q k by
    simp [Datum.param, DynkinType.quantumDatum, DynkinType.d], ← Fin.sum_univ_eq_sum_range] at h
  exact h

end CatLib.WZW.A1Step
