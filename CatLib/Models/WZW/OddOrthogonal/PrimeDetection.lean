/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:55:53 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Sequences
public import CatLib.FusionCategory.Signature.PointedIsing
public import CatLib.FusionCategory.Signature.IsingDecomposition
public import Mathlib.Data.Nat.Nth

/-! # Pointed signatures at an isolated prime rank -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n t b l : ℕ}

namespace Progression
open Signature Witt
variable {p : ℕ} {σ : ℂ ≃+* ℂ}

theorem restrict_one {m d : ℕ} (h : d ∣ m) (u : onRoots σ m 1) : onRoots σ d 1 := by
  intro z e
  apply u
  obtain ⟨w,hw⟩ := Nat.mul_dvd_mul_left 16 h
  rw [hw,pow_mul,e,one_pow]

theorem fixes_two {m : ℕ} (h : onRoots σ m 1) : σ (√(2:ℝ) : ℂ) = (√(2:ℝ) : ℂ) := by
  have e : σ Ising.ζ = Ising.ζ := by
    rw [h _ (by rw [pow_mul,Ising.ζ_pow_sixteen,one_pow]),pow_one]
  rw [← Ising.dimension_spin,Ising.spin_root,map_sub,map_pow,map_pow,e]

theorem fixes_product {a b : ℕ} (u : σ (√a : ℂ) = (√a : ℂ)) (v : σ (√b : ℂ) = (√b : ℂ)) :
    σ (√(↑(a*b:ℕ):ℝ) : ℂ) = (√(↑(a*b:ℕ):ℝ) : ℂ) := by
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity),Complex.ofReal_mul,map_mul,u,v]

/-- Remove the powers of two and of the distinguished prime before
prescribing the other roots of unity to fix. -/
theorem sqrt_away (hp : p.Prime) (a : ℕ) :
    ∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ ∀ σ : ℂ ≃+* ℂ,
      onRoots σ m 1 → σ (√p : ℂ) = (√p : ℂ) → σ (√a : ℂ) = (√a : ℂ) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases small : a ≤ 1
    · refine ⟨1,by decide,by simp,fun σ _ _ => ?_⟩
      interval_cases a <;> simp
    by_cases even : 2 ∣ a
    · obtain ⟨d,rfl⟩ := even
      obtain ⟨m,pos,c,h⟩ := ih d (by omega)
      exact ⟨m,pos,c,fun σ u v => fixes_product (a:=2) (by simpa using fixes_two u) (h σ u v)⟩
    by_cases dv : p ∣ a
    · obtain ⟨d,rfl⟩ := dv
      have d0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at small)
      obtain ⟨m,pos,c,h⟩ := ih d (by nlinarith [hp.two_le])
      exact ⟨m,pos,c,fun σ u v => fixes_product v (h σ u v)⟩
    exact ⟨a,by omega,hp.coprime_iff_not_dvd.mpr dv,fun σ u _ =>
      root_stable (by omega) σ (Nat.odd_iff.mpr (by omega)) u⟩

theorem pointed_away (hp : p.Prime) {y : WittGroup ℂ} (hy : y ∈ pointedSubgroup ℂ) :
    ∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ ∀ σ : ℂ ≃+* ℂ,
      onRoots σ m 1 → σ (√p : ℂ) = (√p : ℂ) → fp σ y = 0 := by
  induction hy using AddSubgroup.closure_induction with
  | mem y h =>
    obtain ⟨X,f,rfl⟩ := h
    let := SimpleClass.fintype ℂ X.C
    obtain ⟨m,pos,c,w⟩ := sqrt_away hp (Fintype.card (SimpleClass X.C))
    refine ⟨m,pos,c,fun σ u v => ?_⟩
    rw [fp_class,(pointed_iff_globalFPDim_eq_rank ℂ).mp f,Complex.ofReal_natCast,
      value,sign,map_natCast,root,Complex.natCast_re,ite_eq_left (w σ u v)]
    rfl
  | zero => exact ⟨1,by decide,by simp,fun σ _ _ => map_zero _⟩
  | add y z _ _ iy iz =>
    obtain ⟨a,h,c,w⟩ := iy
    obtain ⟨b,g,d,t⟩ := iz
    exact ⟨a*b,Nat.mul_pos h g,c.mul_right d,fun σ u v => by
      rw [map_add,w σ (restrict_one (dvd_mul_right _ _) u) v,
        t σ (restrict_one (dvd_mul_left _ _) u) v,zero_add]⟩
  | neg y _ ih =>
    obtain ⟨a,h,c,w⟩ := ih
    exact ⟨a,h,c,fun σ u v => by rw [map_neg,w σ u v,neg_zero]⟩

variable {u : ℕ → ℕ} (hl : l%4=2)
local notation "X" => term hl ∘ u
local notation "J" => classOf Ising.model

theorem prime_test (inj : Function.Injective u) (prime : ∀ i, (rank l (index l (u i))).Prime)
    (s : Finset ℕ) (i : ℕ) {y : WittGroup ℂ} (hy : y ∈ pointedSubgroup ℂ) :
    ∃ σ : ℂ ≃+* ℂ, fp σ y = 0 ∧ fp σ ((X) i) ≠ 0 ∧
      ∀ j ∈ s, j ≠ i → fp σ ((X) j) = 0 := by
  let f := fun j => rank l (index l (u j))
  obtain ⟨m,pos,c,w⟩ := pointed_away (prime i) hy
  let b := ∏ j ∈ s.erase i, f j
  have bp : 0 < b := prod_pos fun j _ => (prime j).pos
  have cb : (f i).Coprime b :=
    Nat.Coprime.prod_right fun j hj => pairwise l (inj.ne (mem_erase.mp hj).1.symm)
  obtain ⟨σ,h,e⟩ := isolate hl (Nat.mul_pos pos bp) (c.mul_right cb)
  have a : onRoots σ (m*b) 1 := fun z hz => (e z hz).trans (pow_one z).symm
  refine ⟨σ,w σ (restrict_one (dvd_mul_right _ _) a)
    (root_fixed (prime i).two_le (Nat.even_iff.mpr (by omega)) σ h),moved σ hl h,?_⟩
  intro j hj ne
  have d : f j ∣ b := dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,hj⟩)
  exact signature_stable (prime j).two_le σ (odd _ _) (restrict_one (dvd_mul_of_dvd_right d _) a)

theorem prime_intersection (inj : Function.Injective u)
    (prime : ∀ i, (rank l (index l (u i))).Prime) :
    AddSubgroup.closure (Set.range (X)) ⊓ pointedSubgroup ℂ = AddSubgroup.zmultiples (2 • (J)) := by
  rw [← pointed_intersection]
  apply le_antisymm
  · rintro y ⟨hy,p⟩
    refine ⟨?_,p⟩
    obtain ⟨f,rfl⟩ := AddSubgroup.exists_finsupp_of_mem_closure_range (X) y hy
    apply AddSubgroup.sum_mem
    intro i hi
    obtain ⟨σ,e,ne,w⟩ := prime_test hl inj prime f.support i p
    change fp σ (∑ j ∈ f.support, f j • (X) j) = 0 at e
    rw [map_sum,Finset.sum_eq_single_of_mem i hi (fun j hj d => by
      rw [map_zsmul,w j hj d,smul_zero]),map_zsmul] at e
    obtain ⟨m,v⟩ := even_of_zero ne e
    obtain ⟨b,_,g⟩ := ((family hl).subfamily inj).square i
    change f i • (X) i ∈ AddSubgroup.zmultiples (J)
    rw [v,← two_mul,mul_comm,mul_smul,show (2:ℤ) • (X) i = (2:ℕ) • (X) i from
      natCast_zsmul _ _,g]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _) _
  apply inf_le_inf_right
  rw [AddSubgroup.zmultiples_le]
  exact (AddSubgroup.zmultiples_le.mpr (AddSubgroup.subset_closure (Set.mem_range_self 0)))
    (((family hl).subfamily inj).ising_mem 0)

def primeIndices (l : ℕ) := Nat.nth fun i => (rank l (index l i)).Prime

theorem prime_range (hl : l%4=2) :
    Set.range (primeIndices l) = {i | (rank l (index l i)).Prime} :=
  Nat.range_nth_of_infinite (infinite_primes hl)

/-- Proposition 7.1, with the paper's generator and its full subsequence of primes. -/
theorem prime_subgroup :
    AddSubgroup.closure (Set.range (term hl ∘ primeIndices l)) ⊓ pointedSubgroup ℂ =
      AddSubgroup.zmultiples (2 • classOf (SlTwo.SU2.wittModel 2)) := by
  have inj : Function.Injective (primeIndices l) :=
    (Nat.nth_strictMono (infinite_primes hl)).injective
  rw [prime_intersection hl inj (Nat.nth_mem_of_infinite (infinite_primes hl)),
    SlTwo.SU2.ising_generator]
  apply le_antisymm
  · rw [AddSubgroup.zmultiples_le]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨((3:ℕ)^3:ℕ),by
      rw [natCast_zsmul,smul_comm _ 2,Fermionic.odd_inverse (by decide : Odd 3)]⟩
  rw [AddSubgroup.zmultiples_le,smul_comm]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

/-- Corollary 6.8 in the original coordinates. -/
def decomposition :
    IsingFamily.Coordinates ≃+ AddSubgroup.closure (Set.range (term hl)) :=
  (family hl).decomposition

end Progression
end CatLib.WZW.TypeB
