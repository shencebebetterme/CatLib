/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:37:03 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Perron
public import CatLib.FusionCategory.Witt.WeakGeneration

/-! # Detecting independence modulo the pointed subgroup with squared automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem value_nat (σ : ℂ ≃+* ℂ) (m : ℕ) : value (σ.trans σ) m = 0 := by
  let x := root (m:ℂ)
  have sq : x^2 = (m:ℂ) := by
    simp only [x,root,Complex.natCast_re,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  have eq : (σ x)^2 = x^2 := by rw [← map_pow,sq,map_natCast]
  have fix : (σ.trans σ) x = x := by
    change σ (σ x) = x
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with e|e
    · rw [e,e]
    · rw [e,map_neg,e,neg_neg]
  rw [value,sign,map_natCast,ite_eq_left fix]
  rfl

theorem pointed_ker (σ : ℂ ≃+* ℂ) : Witt.pointedSubgroup ℂ ≤ (fp (σ.trans σ)).ker := by
  rw [Witt.pointedSubgroup,AddSubgroup.closure_le]
  rintro x ⟨X,h,rfl⟩
  let := SimpleClass.fintype ℂ X.C
  rw [SetLike.mem_coe,AddMonoidHom.mem_ker,fp_class,(pointed_iff_globalFPDim_eq_rank ℂ).mp h,
    Complex.ofReal_natCast,value_nat]

theorem odd_sign {n : ℕ} (h : Odd n) (x : Signs) : n • x = x := by
  have e : 2 • x = 0 := by
    change Additive.ofMul (x.toMul ^ (2:ℕ)) = Additive.ofMul (1:ℤˣ)
    rcases Int.units_eq_one_or x.toMul with h|h <;> simp [h]
  obtain ⟨k,rfl⟩ := h
  rw [add_smul,one_smul,mul_comm,mul_smul,e,smul_zero,zero_add]

variable {A : Type*} [AddCommGroup A] {H : AddSubgroup A} {x : ℕ → A}

/-- Every finite subfamily admits signs detecting its individual coordinates modulo H. -/
def Separated (H : AddSubgroup A) (x : ℕ → A) : Prop :=
  ∀ (i : ℕ) (s : Finset ℕ), ∃ f : A →+ Signs, H ≤ f.ker ∧ f (x i) ≠ 0 ∧
    ∀ j ∈ s, j ≠ i → f (x j) = 0

theorem Separated.odd (h : Separated H x) {u : ℕ → ℕ} (hu : ∀ i, Odd (u i)) :
    Separated H (fun i => u i • x i) := by
  intro i s
  obtain ⟨f,hf,hi,hj⟩ := h i s
  refine ⟨f,hf,?_,?_⟩
  · rwa [map_nsmul,odd_sign (hu i)]
  · intro j hj' ne
    rw [map_nsmul,hj j hj' ne,smul_zero]

theorem Separated.sums (h : Separated H x) :
    Function.Injective (fun s : Finset ℕ => (QuotientAddGroup.mk' H) (∑ i ∈ s, x i)) := by
  have aux (s t : Finset ℕ) (e : (QuotientAddGroup.mk' H) (∑ i ∈ s, x i) =
      (QuotientAddGroup.mk' H) (∑ i ∈ t, x i)) : s ⊆ t := by
    intro i hi
    by_contra hn
    obtain ⟨f,hf,fi,fj⟩ := h i (s ∪ t)
    have k := hf (show (∑ j ∈ s, x j) - (∑ j ∈ t, x j) ∈ H from
      (QuotientAddGroup.eq_iff_sub_mem).mp e)
    rw [AddMonoidHom.mem_ker,map_sub,map_sum,map_sum,Finset.sum_eq_single_of_mem i hi
      (fun j hj ne => fj j (Finset.mem_union_left _ hj) ne),
      Finset.sum_eq_zero (fun j hj => fj j (Finset.mem_union_right _ hj)
        (by rintro rfl;contradiction)),sub_zero] at k
    exact fi k
  exact fun s t e => Finset.Subset.antisymm (aux s t e) (aux t s e.symm)

theorem Separated.injective (h : Separated H x) :
    Function.Injective (fun i => (QuotientAddGroup.mk' H) (x i)) := by
  intro i j e
  have eq : ({i} : Finset ℕ) = {j} := h.sums (by simpa using e)
  simpa using eq

end CatLib.Signature
