/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:26:26 +08:00
-/
module

public import CatLib.Modular.WZW.HighestFactors

/-! # Projecting ordered factors onto the highest line

The second tensorand of each nonconstant term lowers the height.
The projection of that leg to the highest weight therefore sees only
the identity term, even when the first tensorand is arbitrary.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable {t : DynkinType} (k : ℕ)
local notation "D" => t.quantumDatum k

theorem IsReducedWord.height_neg {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) {n : ℕ} (hn : 0 < n) :
    t.height (Weyl.degree (D) l (displacement (D) .neg i n)) < 0 := by
  have e : displacement (D) .neg i n = -displacement (D) .pos i n := by
    funext j
    simp [displacement]
  have hm (b : Fin t.rank → ℤ) : Weyl.degree (D) l (-b) = -Weyl.degree (D) l b := by
    clear h
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [degree_cons, degree_cons, ih]
      funext u
      simp [reflectedDegree]
      ring
  rw [e, hm, map_neg, neg_lt_zero]
  exact h.height_pos k hn

end DynkinType

namespace Weight
section
variable {t : DynkinType} {k ℓ : ℕ} (a : Weight t ℓ)
  {X Y : t.WeightModules k}
  (hm : ∀ i, t.height (X.p.degree i) ≤ t.height a.degree)
  (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
local notation "D" => t.quantumDatum k
local notation "P" => LinearMap.lTensor Y.obj.V (X.p.proj a.degree)
theorem basis_height_le [Simple X] {x : X.obj.V}
    (fac : ∀ i, quantumFactorial ((t.quantumDatum k).param i) (a.val i) ≠ 0)
    (hx : GradedHighest a.val X x) (b : X.Index) :
    t.height (X.p.degree b) ≤ t.height a.degree := by
  have hb : X.p.proj (X.p.degree b) (X.p.basis b) = X.p.basis b := by simp
  by_contra! lt
  exact lt.ne (congrArg t.height (a.eq_of_height_ge_of_factorial fac hx hb (X.p.basis.ne_zero b) lt.le))

include hm hX

/-- A conjugated lowering divided power has no component on the highest line. -/
theorem proj_lowerRoot_of_maximal {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) {n : ℕ} (hn : 0 < n) (u : X.obj.V) :
    X.p.proj a.degree (X.obj.ρ (rootVector (D) l .neg i n) u) = 0 := by
  suffices e : X.p.proj a.degree * X.obj.ρ (rootVector (D) l .neg i n) = 0 from
    LinearMap.congr_fun e u
  apply X.p.basis.ext
  intro b
  have hb : X.p.proj (X.p.degree b) (X.p.basis b) = X.p.basis b := by simp
  have hle := hm b
  have he := rootVector_shift hX l .neg i n hb
  have hh := X.p.projectors.apply_of_mem (b := X.p.degree b +
      Weyl.degree (D) l (displacement (D) .neg i n))
    (x := X.obj.ρ (rootVector (D) l .neg i n) (X.p.basis b)) ⟨_, he⟩ a.degree
  change X.p.proj a.degree _ = _ at hh
  rw [Module.End.mul_apply, hh, ite_eq_right, LinearMap.zero_apply]
  intro eq
  have hr := h.height_neg k hn
  have hs := congrArg t.height eq
  rw [map_add] at hs
  omega

theorem proj_rootFactor_of_maximal {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) (u : Y.obj.V ⊗[ℂ] X.obj.V) :
    P (rootFactor Y X hY hX l i u) = P u := by
  induction u using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul y v =>
    rw [rootFactor_tmul, map_sum, Finset.sum_eq_single_of_mem 0
      (Finset.mem_range.mpr (Nat.succ_pos _))]
    · simp only [← word_conj_dp hX, ← word_conj_dp hY, dp_zero, map_one,
        LinearEquiv.conj_apply_apply, Module.End.one_apply, LinearEquiv.apply_symm_apply,
        RootSeries.coefficient_zero, one_smul]
    · intro n _ hn
      rw [map_smul, LinearMap.lTensor_tmul, a.proj_lowerRoot_of_maximal hm hX h (Nat.pos_of_ne_zero hn),
        TensorProduct.tmul_zero, smul_zero]

theorem proj_factorsFrom_of_maximal (l m : List (Fin t.rank)) (h : t.IsReducedWord (l ++ m))
    (u : Y.obj.V ⊗[ℂ] X.obj.V) :
    P (factorsFrom Y X hY hX l m u) = P u := by
  induction m generalizing l u with
  | nil => rfl
  | cons i m ih =>
    rw [factorsFrom, LinearEquiv.trans_apply, ih _ (by simpa), a.proj_rootFactor_of_maximal hm hX hY h]

theorem proj_longestFactors_of_maximal (u : Y.obj.V ⊗[ℂ] X.obj.V) :
    P (factors Y X hY hX t.longestWord u) = P u :=
  a.proj_factorsFrom_of_maximal hm hX hY [] _ t.longestWord_reduced u

variable {x : X.obj.V} (hx : X.p.proj a.degree x = x)
include hx

private theorem maximal_root {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) {n : ℕ} (hn : 0 < n) :
    X.obj.ρ (rootVector (D) l .pos i n) x = 0 := by
  let d := a.degree + Weyl.degree (D) l (displacement (D) .pos i n)
  have hlt : t.height a.degree < t.height d := by
    unfold d
    rw [map_add]
    exact lt_add_of_pos_right _ (h.height_pos k hn)
  let v := X.obj.ρ (rootVector (D) l .pos i n) x
  have hv : X.p.proj d v = v := rootVector_shift hX l .pos i n hx
  apply X.p.basis.ext_elem
  intro b
  have e := X.p.proj_repr d v b
  have ne : X.p.degree b ≠ d := fun eq => hlt.not_ge (eq ▸ hm b)
  rw [hv, ite_eq_right ne] at e
  rw [map_zero, Finsupp.zero_apply]
  exact e

private theorem maximal_factor {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) (y : Y.obj.V) :
    rootFactor X Y hX hY l i (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y := by
  rw [rootFactor_tmul, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp only [← word_conj_dp hX, ← word_conj_dp hY, dp_zero, map_one,
      LinearEquiv.conj_apply_apply, Module.End.one_apply, LinearEquiv.apply_symm_apply,
      RootSeries.coefficient_zero, one_smul]
  · intro n _ hn
    rw [a.maximal_root hm hX hx h (Nat.pos_of_ne_zero hn), TensorProduct.zero_tmul, smul_zero]

theorem factorsFrom_maximal (l m : List (Fin t.rank)) (h : t.IsReducedWord (l ++ m))
    (y : Y.obj.V) : factorsFrom X Y hX hY l m (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y := by
  induction m generalizing l with
  | nil => rfl
  | cons i m ih =>
    rw [factorsFrom, LinearEquiv.trans_apply, a.maximal_factor hm hX hY hx h]
    exact ih _ (by simpa)

end

variable {t : DynkinType} {k : ℕ} (a : Weight t k)
  {X Y : t.WeightModules k} [Simple X] {x : X.obj.V}
  (hx : GradedHighest a.val X x) (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
local notation "D" => t.quantumDatum k
local notation "P" => LinearMap.lTensor Y.obj.V (X.p.proj a.degree)
include hx hX

theorem proj_lowerRoot {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) {n : ℕ} (hn : 0 < n) (u : X.obj.V) :
    X.p.proj a.degree (X.obj.ρ (rootVector (D) l .neg i n) u) = 0 :=
  a.proj_lowerRoot_of_maximal (a.basis_height_le a.coord_factorial_ne_zero hx) hX h hn u

theorem proj_rootFactor {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) (u : Y.obj.V ⊗[ℂ] X.obj.V) :
    P (rootFactor Y X hY hX l i u) = P u :=
  a.proj_rootFactor_of_maximal (a.basis_height_le a.coord_factorial_ne_zero hx) hX hY h u

theorem proj_factorsFrom (l m : List (Fin t.rank)) (h : t.IsReducedWord (l ++ m))
    (u : Y.obj.V ⊗[ℂ] X.obj.V) :
    P (factorsFrom Y X hY hX l m u) = P u :=
  a.proj_factorsFrom_of_maximal (a.basis_height_le a.coord_factorial_ne_zero hx) hX hY l m h u

theorem proj_longestFactors (u : Y.obj.V ⊗[ℂ] X.obj.V) :
    P (factors Y X hY hX t.longestWord u) = P u :=
  a.proj_longestFactors_of_maximal (a.basis_height_le a.coord_factorial_ne_zero hx) hX hY u

end Weight
end CatLib.WZW
