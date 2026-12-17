/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:25:08 +08:00
-/
module

public import CatLib.Modular.WZW.TypeAClosure
public import CatLib.Modular.WZW.ColumnInduction
public import CatLib.Modular.WZW.ProbeMultiplicity
public import CatLib.Modular.WZW.AlcoveOrthogonality

/-! # The type A Weyl formula from vector products

Weighted multiplicities fix the ratio of the dimensions across a single
box addition. Every weight is reached by such additions. Orthogonality
then identifies the full character of each actual simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 1 ≤ n)
local notation "T" => A n hn

theorem dimension (h : (T).LongestAction k) (x : Weight (T) k) : h.dimension x = (x.qdim : ℂ) := by
  refine dimension_of_column_ratios h (fun _ => rfl) ?_ x
  intro a b j hj
  have hk : 1 ≤ k := by
    have he : (b.val j : ℤ) = (a.val j : ℤ) + 1 := by
      have h := congrFun hj j
      simpa [Weight.degree, Pi.add_apply, columnStep] using h
    have le := ((T).coord_le_level b.val j).trans b.property
    omega
  have e : b.degree = a.degree + eps (Fin.castSucc (n := n) j) := by
    rw [hj]
    congr 1
    ext i
    simp only [columnStep, eps, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  obtain ⟨_,f,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk a (exterior hn hk 1)
    (Nat.add_le_add a.property (exterior_level hn 1))
  refine ratio_of_probeDifference hk a _ f d (multiplicityFree_minuscule hk _ (exterior_minuscule hn hk 1)) b ?_
    (vector_difference hn hk a f d _)
  rw [vector_verlinde hn hk]
  exact ite_eq_left ⟨_,e⟩

theorem characters (a : Weight (T) k) : a.HasAlcoveCharacter :=
  (closed hn k).characters (dimension hn _) a

end CatLib.WZW.TypeA
