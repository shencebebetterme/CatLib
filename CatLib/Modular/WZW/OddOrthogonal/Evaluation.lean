/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:24:59 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBPosition
public import CatLib.Modular.WZW.TypeBOrbit
public import CatLib.Modular.WZW.HighestFactors
public import CatLib.Modular.WZW.GlobalDimension

/-! # Vacuum evaluations of type B roots in orthogonal coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType RootPairing QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType)

/-- Evaluation on a vector in simple coroot coordinates. -/
def evaluation (x : Fin t.rank → ℝ) : (Fin t.rank → ℤ) →+ ℝ where
  toFun a := ∑ i, x i * a i
  map_zero' := by simp
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]

theorem evaluate_root (i : (t.realisation ℝ).idx) (x : Fin t.rank → ℝ) :
    (t.rootPairing ℝ).root' i x = evaluation t x (t.rootDegree i) := by
  change _ = ∑ j, x j * (t.rootDegree i j : ℝ)
  conv_lhs => rw [pi_eq_sum_univ' x,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,← t.simple_coroot ℝ j,root'_coroot_eq_pairing,
    ← (t.rootPairing ℝ).algebraMap_pairingIn ℤ,algebraMap_int_eq]
  rfl

theorem degree_injective : Function.Injective t.rootDegree := by
  intro i j e
  apply (t.rootPairing ℝ).root.injective
  apply (LinearMap.IsPerfPair.bijective_left (t.rootPairing ℝ).toLinearMap).injective
  apply LinearMap.ext
  intro x
  exact (evaluate_root t i x).trans (by rw [e,← evaluate_root])

set_option maxHeartbeats 700000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "L" => Fin n → ℤ
local notation "R" => DynkinType.rootPairing (B n hn) ℝ
local notation "U" => spinNode hn

def atVacuum (k : ℕ) := evaluation (T) (Weight.vacuum (T) k).shifted

theorem eval_cartan (k : ℕ) (j : Fin n) :
    atVacuum hn k ((T).cartan j) = if j.val + 1 = n then 1/2 else 1 := by
  have e := (Weight.vacuum (T) k).rootValue_simple j
  unfold Weight.rootValue simplePositive at e
  rw [evaluate_root, rootDegree_simple] at e
  unfold atVacuum
  rw [e]
  simp [Weight.vacuum,d,lacing]
  split <;> norm_num

theorem eval_eps (k : ℕ) (j : Fin n) :
    atVacuum hn k (eps j) = n - (j.val : ℝ) - 1/2 := by
  suffices ∀ m : ℕ, ∀ i : Fin n, n ≤ i.val + m →
      atVacuum hn k (eps i) = n - (i.val : ℝ) - 1/2 from this n j (by omega)
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    by_cases h : i.val+1 = n
    · rw [eps_last hn i h,eval_cartan,ite_eq_left h]
      have : (i.val:ℝ)+1 = n := by exact_mod_cast h
      linarith
    · let l : Fin n := ⟨i.val+1,by omega⟩
      rw [← eps_step hn i l rfl,map_add,ih l (by dsimp [l]; omega),
        eval_cartan,ite_eq_right h]
      simp [l]
      ring

def Occurs (x : L) : Prop := ∃ i : ((T).realisation ℝ).idx, (T).rootDegree i = x

theorem Occurs.positive {x : L} (h : Occurs hn x) (pos : 0 < atVacuum hn 0 x) :
    ∃ i : (T).PositiveRoot, (T).rootDegree i.val = x := by
  let := (R).indexNeg
  obtain ⟨i,rfl⟩ := h
  rcases RootPairing.Base.IsPos.or_neg ((T).base ℝ) i with p|p
  · exact ⟨⟨i,p⟩,rfl⟩
  have hp : 0 < (R).root' (-i) (Weight.vacuum (T) 0).shifted :=
    ((Weight.vacuum (T) 0).rootValue_mem ⟨-i,p⟩).1
  simp only [root',root_neg_index,map_neg,LinearMap.neg_apply,neg_pos] at hp
  have he : (R).root' i (Weight.vacuum (T) 0).shifted < 0 := hp
  rw [evaluate_root] at he
  exact (pos.not_gt he).elim

theorem occurs_cartan (i : Fin n) : Occurs hn ((T).cartan i) :=
  ⟨(T).simpleIndex ℝ i,(T).rootDegree_simple _⟩

theorem Occurs.reflect {x : L} (h : Occurs hn x) (i : Fin n) :
    Occurs hn (x - x i • (T).cartan i) := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨_,((T).rootDegree_reflect 0 i j).symm⟩

end CatLib.WZW.TypeB
