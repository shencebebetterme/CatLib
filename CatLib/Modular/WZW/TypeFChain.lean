/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:19:56 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFSimple
public import CatLib.Modular.WZW.HighestTensorCoefficient
public import CatLib.HopfAlgebra.Quantum.WeightWord

/-! # The first four vertices of the F₄ short-root string

The right-hand path starts at the highest vertex and lowers along
3, 2, 1. On the other factor we follow a path in the opposite order.
Normalize each left lowering so its reverse raising cancels the
right-hand arrow, including the torus factor in the coproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF.Chain
open DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.F4Vector WeightModule
open MinusculeOrbit TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : ℕ} {a : Weight .F₄ k}
local notation "D" => DynkinType.quantumDatum F₄ k
local notation "X" => a.alcoveModule
local notation "Y" => F4Short.module26 k
local notation "B" => graph.basis (D) valid
local notation "T" => WeightModule.tensor (X) (Y)

/-- Index on the right-hand path, viewed as a graph vertex. -/
def vertex (j : Fin 4) : Fin 26 := ⟨j.val,by omega⟩

theorem edge : ∀ j : Fin 4, j ≠ 0 →
    arrow .neg (-j) (vertex (j-1)) = some (vertex j,0) := by decide

theorem edge_weight : ∀ j : Fin 4, j ≠ 0 →
    label (vertex (j-1)) (-j) = 1 := by decide

private theorem up : ∀ i j : Fin 4, arrow .pos i (vertex j) =
    if j ≠ 0 ∧ i = -j then some (vertex (j-1),0) else none := by decide

private theorem up₂ : ∀ i j : Fin 4, graph.second .pos i (vertex j) = none := by decide

theorem right_raise (i j : Fin 4) (n : ℕ) (hn : 0 < n) :
    (Y).obj.ρ (dp (D) .pos i n) ((B) (vertex j)) =
      if j ≠ 0 ∧ i = -j ∧ n = 1 then (B) (vertex (j-1)) else 0 := by
  change (graph.representation (D) valid).ρ _ _ = _
  rw [graph.dp_basis]
  match n with
  | 1 =>
    have h : graph.column .pos i (vertex j) 1 =
        if j ≠ 0 ∧ i = -j then some (vertex (j-1),0) else none := up i j
    simp only [h,and_true]
    split
    · change (graph.two (D))^0 • (B) _ = _
      rw [pow_zero,one_smul]
    · rfl
  | 2 =>
    have h : graph.column .pos i (vertex j) 2 = none := up₂ i j
    rw [h,ite_eq_right (by omega)]
    rfl
  | _+3 =>
    rw [ite_eq_right (by omega)]
    rfl

/-- A homogeneous vector on the left with one possible raising arrow. -/
structure Linked (a : Weight .F₄ k) (d : Fin 4 → ℤ) (x : a.alcoveModule.obj.V)
    (j : Fin 4) (y : a.alcoveModule.obj.V) : Prop where
  proj : a.alcoveModule.p.proj d x = x
  raise : ∀ i n, 0 < n → a.alcoveModule.obj.ρ (dp (F₄.quantumDatum k) .pos i n) x =
    if i = j ∧ n = 1 then -weight ((F₄.quantumDatum k).param i) (-1) • y else 0

namespace Linked
variable {d : Fin 4 → ℤ} {x y : a.alcoveModule.obj.V} {i j : Fin 4}

theorem top (a : Weight .F₄ k) (j : Fin 4) : Linked a a.degree a.alcoveVector j 0 := by
  refine ⟨a.alcoveVector_highest.proj,fun i n hn => ?_⟩
  simp [a.alcoveVector_highest.killed i n hn]

theorem highestAt (h : Linked a d x j y) (hne : i ≠ j) : (X).HighestAt i d x := by
  refine ⟨a.alcoveModule_integral _ _ h.proj,fun n hn => ?_⟩
  rw [h.raise i n hn,ite_eq_right (fun he => hne he.1)]

theorem next (h : Linked a d x j y) (hne : i ≠ j)
    (hz : (X).obj.ρ (dp (D) .neg i 1) y = 0)
    (m : ℕ) (hm : d i = (m : ℤ)) (hp : 0 < m)
    (hc : quantumInteger ℂ ((D).param i) m ≠ 0) :
    ∃ z, Linked a (d + displacement (D) .neg i 1) z i x := by
  let c := quantumInteger ℂ ((D).param i) m
  let b := -weight ((D).param i) (-1)
  have hw := h.highestAt hne
  refine ⟨(b / c) • (X).obj.ρ (dp (D) .neg i 1) x, ⟨?_,?_⟩⟩
  · rw [map_smul,(X).proj_dp_of_proj h.proj]
  intro l n hn
  rw [map_smul]
  by_cases hl : l = i
  · subst l
    by_cases he : n = 1
    · subst n
      rw [hw.raise hm (r := 1) (t := 1) hp le_rfl, choose_one,
        Nat.sub_add_cancel hp, Nat.sub_self,dp_zero,map_one,Module.End.one_apply,
        smul_smul,div_mul_cancel₀ _ hc,ite_eq_left ⟨rfl,rfl⟩]
    · rw [hw.raise_past (by omega),smul_zero,ite_eq_right (by simp [he])]
  rw [← Module.End.mul_apply,← map_mul,dp_cross (D) hl,map_mul,Module.End.mul_apply,
    h.raise l n hn,ite_eq_right (show ¬ (l = i ∧ n = 1) from fun he => hl he.1)]
  split
  · rw [map_smul,hz,smul_zero,smul_zero]
  · rw [map_zero,smul_zero]

theorem tensor_proj (h : Linked a d x j y) (r : Fin 4) :
    (T).p.proj (d + label (vertex r)) (x ⊗ₜ[ℂ] (B) (vertex r)) =
      x ⊗ₜ[ℂ] (B) (vertex r) := by
  apply proj_tmul (X) (Y) h.proj
  change (Y).p.proj _ ((Y).p.basis (vertex r)) = _
  rw [WeightBasis.proj_basis,ite_eq_left (show (Y).p.degree (vertex r) = label (vertex r) from rfl)]
  rfl

/-- A single term of the tensor has at most two raising arrows. -/
theorem tensor_raise (h : Linked a d x j y) (r : Fin 4) (he : j ≠ -r)
    (i : Fin 4) (n : ℕ) (hn : 0 < n) :
    (T).obj.ρ (dp (D) .pos i n) (x ⊗ₜ[ℂ] (B) (vertex r)) =
      (if i = j ∧ n = 1 then
        (weight ((D).param i) (label (vertex r) i) * -weight ((D).param i) (-1)) •
          (y ⊗ₜ[ℂ] (B) (vertex r)) else 0) +
      (if r ≠ 0 ∧ i = -r ∧ n = 1 then x ⊗ₜ[ℂ] (B) (vertex (r-1)) else 0) := by
  change (FiniteModuleRep.tensor (X).obj (Y).obj).ρ _ _ = _
  by_cases h₁ : n = 1
  · subst n
    have hy : HasWeight (D) (Y).obj (label (vertex r)) ((B) (vertex r)) :=
      graph.toral_basis (D) valid _
    rw [step_tensor (D) .pos i ((X).hasWeight_of_proj h.proj) hy,
      h.raise i 1 (by decide),right_raise i r 1 (by decide),leftExp,rightExp,
      weight_zero,one_smul]
    split_ifs <;> simp only [smul_tmul',smul_smul,tmul_zero,zero_tmul,smul_zero]
  rw [ite_eq_right (show ¬ (i = j ∧ n = 1) from fun h => h₁ h.2),
    ite_eq_right (by simp [h₁]),zero_add]
  by_cases hj : i = j
  · subst i
    refine kills_tensor (D) .pos j (l := 1) (r := 0) ?_ ?_ (by omega)
    · intro m hm
      rw [h.raise _ _ (by omega),ite_eq_right (by omega)]
    · intro m hm
      rw [right_raise _ _ _ hm,ite_eq_right (by simp [he])]
  refine kills_tensor (D) .pos i (l := 0) (r := 1) ?_ ?_ (by omega)
  · exact (h.highestAt hj).killed
  · intro m hm
    rw [right_raise _ _ _ (by omega),ite_eq_right (by omega)]

end Linked
end CatLib.WZW.TypeF.Chain
