/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:19:39 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Square

/-! # The two orientations of an orthogonal vector graph -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "o" => fusionUnitClass (C:=C) ℂ
variable {n m : ℕ} {x i j k z : SimpleClass C} {a b c d : YoungDiagram}
variable {r : RibbonStructure C} {g : Graph n x} {w s : ℂ}
variable {q D : ℂ}
open Complex
open scoped ComplexConjugate
local notation "T" => twistScalar ℂ r
local notation "d" => ribbonSimpleDimension r
local notation "X" => SimpleClass.rep x

/-- Edge ratios and the value of a closed strand fix the parameters of
the comparison. Reversing the orientation exchanges the two nontrivial
summands of the tensor square. -/
structure VectorData (n : ℕ) (x : SimpleClass C) (r : RibbonStructure C) (q D w s : ℂ)
    extends Graph n x where
  periodic : ∀ m, shape (m+2) = shape m
  root : IsPrimitiveRoot w (4*n)
  direction : w = q^2 ∨ w = (q^2)⁻¹
  sign : s * w^n = I
  phase : ∀ m j i u, Move n (shape m j).val (shape (m+1) i).val u →
    twistScalar ℂ r i = twistScalar ℂ r j * s * w^u
  dim : ribbonSimpleDimension r x = D
  loop : (q - q⁻¹) * (D - 1) = 2*I
  norm : ‖q‖ = 1
  nontrivial : D ≠ -1

namespace VectorData

variable (V : VectorData n x r q D w s)
local notation "G" => V.toGraph
include V

theorem nonzero : w ≠ 0 := V.root.ne_zero (by have := V.rank; omega)

theorem twist : T x = I := by
  have e := (fusionUnitClassRepIso ℂ (C:=C) ⊗ᵢ Iso.refl X) ≪≫ (λ_ X)
  obtain ⟨u,h⟩ := (V.edge 0 (o) x).mp ⟨e.symm.retract⟩
  have z := V.phase _ _ _ _ h
  rw [V.unit] at h
  rw [(from_bot V.rank h).2,zpow_natCast,twistScalar_vacuum_over,one_mul,V.sign] at z
  exact z

theorem pair : T (G).row = T x ^ 2 * w ∧ T (G).col = T x ^ 2 * w⁻¹ := by
  have e := V.phase _ _ _ _ (G).left
  have f := V.phase _ _ _ _ (G).right
  rw [zpow_add₀ V.nonzero,zpow_one,zpow_natCast] at e
  rw [zpow_sub₀ V.nonzero,zpow_one,zpow_natCast,div_eq_mul_inv] at f
  constructor
  · rw [e,← mul_assoc,mul_assoc _ s,V.sign,V.twist,sq]
  rw [f,← mul_assoc,mul_assoc _ s,V.sign,V.twist,sq]

theorem phases : Phases G r w s := by
  refine ⟨V.root,fun h => I_ne_zero (by rw [← V.sign,h,zero_mul]),V.phase,?_⟩
  intro i e ne
  rcases (((G).support i).mp e).resolve_left ne with rfl|rfl
  · exact ⟨1,.inl rfl,by rw [zpow_one]; exact V.pair.1⟩
  exact ⟨-1,.inr rfl,by rw [zpow_neg,zpow_one]; exact V.pair.2⟩

theorem q_ne : q ≠ 0 := norm_ne_zero_iff.mp (by rw [V.norm]; exact one_ne_zero)

theorem nonreal : q^2 ≠ -1 := by
  intro h
  have e : w^2 = 1 := by
    rcases V.direction with f|f <;> rw [f,h] <;> norm_num
  have : (2:ℕ) = 0 := V.root.pow_inj (by have := V.rank; omega)
    (by have := V.rank; omega) (e.trans (pow_zero _).symm)
  omega

theorem oriented : ∃ i j : L, i ≠ (o) ∧ j ≠ (o) ∧ i ≠ j ∧
    T i = (I*q)^2 ∧ T j = (-I*q⁻¹)^2 ∧
    ∀ l : L, Edge X x l ↔ l = (o) ∨ l = i ∨ l = j := by
  have a : (G).row ≠ (o) := by
    intro e
    have v := congrArg (V.shape 2) e
    rw [Graph.row,Equiv.apply_symm_apply] at v
    have u := congrArg Subtype.val v
    change rowTwo = _ at u
    rw [show V.shape 2 = V.shape 0 from V.even 1,V.unit] at u
    exact notMem_bot _ (u ▸ second.top)
  have b : (G).col ≠ (o) := by
    intro e
    have v := congrArg (V.shape 2) e
    rw [Graph.col,Equiv.apply_symm_apply] at v
    have u := congrArg Subtype.val v
    change rowTwo.transpose = _ at u
    rw [show V.shape 2 = V.shape 0 from V.even 1,V.unit] at u
    exact notMem_bot _ (u ▸ third.top)
  have c : (G).row ≠ (G).col := by
    intro e
    have v := congrArg (V.shape 2) e
    rw [Graph.row,Graph.col,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at v
    have u : rowTwo = rowTwo.transpose := congrArg Subtype.val v
    exact (by decide : (0,1) ∉ rowTwo.transpose) (u ▸ second.top)
  obtain ⟨p,t⟩ := V.pair
  rcases V.direction with e|e
  · refine ⟨_,_,a,b,c,?_,?_,(G).support⟩
    · rw [p,e,V.twist,mul_pow]
    rw [t,e,V.twist,mul_pow,inv_pow,neg_sq]
  refine ⟨_,_,b,a,c.symm,?_,?_,fun l => by rw [(G).support,or_comm (a:=l=(G).row)]⟩
  · rw [t,e,V.twist,inv_inv,mul_pow]
  rw [p,e,V.twist,mul_pow,inv_pow,neg_sq]

end VectorData
end CatLib.WZW.OrthogonalDiagram
