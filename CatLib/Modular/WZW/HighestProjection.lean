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
variable {t : DynkinType} {k : ℕ} (a : Weight t k)
  {X Y : t.WeightModules k} [Simple X] {x : X.obj.V}
  (hx : GradedHighest a.val X x) (hX : X.HasIntegralWeights) (hY : Y.HasIntegralWeights)
local notation "D" => t.quantumDatum k
local notation "P" => LinearMap.lTensor Y.obj.V (X.p.proj a.degree)
include hx hX

/-- A conjugated lowering divided power has no component on the highest line. -/
theorem proj_lowerRoot {l m : List (Fin t.rank)} {i : Fin t.rank}
    (h : t.IsReducedWord (l ++ i :: m)) {n : ℕ} (hn : 0 < n) (u : X.obj.V) :
    X.p.proj a.degree (X.obj.ρ (rootVector (D) l .neg i n) u) = 0 := by
  suffices e : X.p.proj a.degree * X.obj.ρ (rootVector (D) l .neg i n) = 0 from
    LinearMap.congr_fun e u
  apply X.p.basis.ext
  intro b
  have hb : X.p.proj (X.p.degree b) (X.p.basis b) = X.p.basis b := by simp
  have hle : t.height (X.p.degree b) ≤ t.height a.degree := by
    by_contra! lt
    exact lt.ne (congrArg t.height (a.eq_of_height_ge hx hb (X.p.basis.ne_zero b) lt.le))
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

theorem proj_rootFactor {l m : List (Fin t.rank)} {i : Fin t.rank}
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
      rw [map_smul, LinearMap.lTensor_tmul, a.proj_lowerRoot hx hX h (Nat.pos_of_ne_zero hn),
        TensorProduct.tmul_zero, smul_zero]

theorem proj_factorsFrom (l m : List (Fin t.rank)) (h : t.IsReducedWord (l ++ m))
    (u : Y.obj.V ⊗[ℂ] X.obj.V) :
    P (factorsFrom Y X hY hX l m u) = P u := by
  induction m generalizing l u with
  | nil => rfl
  | cons i m ih =>
    rw [factorsFrom, LinearEquiv.trans_apply, ih _ (by simpa), a.proj_rootFactor hx hX hY h]

theorem proj_longestFactors (u : Y.obj.V ⊗[ℂ] X.obj.V) :
    P (factors Y X hY hX t.longestWord u) = P u :=
  a.proj_factorsFrom hx hX hY [] _ t.longestWord_reduced u

end Weight
end CatLib.WZW
