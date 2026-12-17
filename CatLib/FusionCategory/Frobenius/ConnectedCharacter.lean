/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:55:58 +08:00
-/
module

public import CatLib.NumberTheory.IntegralPowerSums
public import CatLib.FusionCategory.Frobenius.IntegralCharacter

/-! # Integral characters from words with connected support

A word whose letters split into two mutually commuting sets factors
as a product of commuting subwords. Power traces on each smaller set
control the spectrum of the corresponding factor, hence of the product.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Constituent
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem integral_commuting_product (A B : End ℂ V) (c : Commute A B)
    (a : ∀ m : ℕ, 0 < m → IsIntegral ℤ (LinearMap.trace ℂ V (A^m)))
    (b : ∀ m : ℕ, 0 < m → IsIntegral ℤ (LinearMap.trace ℂ V (B^m))) :
    IsIntegral ℤ (LinearMap.trace ℂ V (A*B)) := by
  suffices ∀ x, End.HasEigenvalue (A*B) x → IsIntegral ℤ x by
    simpa only [pow_one] using trace_pow_isIntegral_of_integral_eigenvalues (A*B) this 1
  intro x hx
  by_cases x0 : x = 0
  · rw [x0]; exact isIntegral_zero
  let U := End.eigenspace (A*B) x
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hx
  have mem : ∀ ⦃v⦄, v ∈ U → B v ∈ U :=
    End.mapsTo_genEigenspace_of_comm (c.mul_left (Commute.refl B)) x 1
  obtain ⟨y,hy⟩ := End.exists_eigenvalue (B.restrict mem)
  obtain ⟨v,hv⟩ := hy.exists_hasEigenvector
  have nz : v.val ≠ 0 := fun e => hv.2 (Subtype.ext e)
  have byv : B v.val = y • v.val := congrArg Subtype.val hv.apply_eq_smul
  have py := End.mem_eigenspace_iff.mp v.property
  rw [End.mul_apply,byv,map_smul] at py
  have yn : y ≠ 0 := by
    intro z
    rw [z,zero_smul] at py
    exact (smul_ne_zero x0 nz) py.symm
  have ay : A.HasEigenvalue (x/y) := by
    apply End.hasEigenvalue_of_hasEigenvector (x := v.val)
    refine ⟨End.mem_eigenspace_iff.mpr ?_,nz⟩
    rw [div_eq_inv_mul,mul_smul,← py,inv_smul_smul₀ yn]
  have by' : B.HasEigenvalue y :=
    End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr byv,nz⟩
  simpa only [div_mul_cancel₀ _ yn] using
    (isIntegral_eigenvalue_of_integral_traces A a ay).mul
      (isIntegral_eigenvalue_of_integral_traces B b by')

/-- Every partition into two nonempty parts has a noncommuting pair across it. -/
def ConnectedSupport (l : List G) : Prop :=
  ∀ A B : Finset G, A ⊂ l.toFinset → B ⊂ l.toFinset → l.toFinset ⊆ A ∪ B →
    ∃ a ∈ A, ∃ b ∈ B, ¬ Commute a b

theorem factor_word {A B : Finset G} (c : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (l : List G) (h : l.toFinset ⊆ A ∪ B) :
    ∃ x y : List G, x.toFinset ⊆ A ∧ y.toFinset ⊆ B ∧ l.prod = x.prod * y.prod := by
  induction l with
  | nil => exact ⟨[],[],by simp⟩
  | cons a l ih =>
    rw [List.toFinset_cons,Finset.insert_subset_iff] at h
    obtain ⟨x,y,hx,hy,e⟩ := ih h.2
    rw [List.prod_cons,e]
    rcases Finset.mem_union.mp h.1 with ha|ha
    · exact ⟨a::x,y,by simp [Finset.insert_subset_iff,ha,hx],hy,by rw [List.prod_cons,mul_assoc]⟩
    have hc := Commute.list_prod_right x a fun b hb => (c b (hx (List.mem_toFinset.mpr hb)) a ha).symm
    exact ⟨x,a::y,hx,by simp [Finset.insert_subset_iff,ha,hy],by rw [List.prod_cons,hc.left_comm]⟩

private theorem power_word (l : List G) (m : ℕ) :
    ∃ y : List G, y.toFinset ⊆ l.toFinset ∧ y.prod = l.prod ^ m := by
  induction m with
  | zero => exact ⟨[],by simp⟩
  | succ m ih =>
    obtain ⟨y,hy,e⟩ := ih
    exact ⟨y ++ l,by rw [List.toFinset_append]; exact Finset.union_subset hy (Finset.Subset.refl _),
      by rw [List.prod_append,e,pow_succ]⟩

theorem trace_of_connected (ρ : Representation ℂ G V) (s : Set G)
    (test : ∀ l : List G, (∀ g ∈ l, g ∈ s) → ConnectedSupport l →
      IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod))) (l : List G)
    (hl : ∀ g ∈ l, g ∈ s) : IsIntegral ℤ (LinearMap.trace ℂ V (ρ l.prod)) := by
  induction hs : l.toFinset using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    subst S
    by_cases con : ConnectedSupport l
    · exact test l hl con
    unfold ConnectedSupport at con
    push Not at con
    obtain ⟨A,B,ha,hb,u,c⟩ := con
    obtain ⟨x,y,hx,hy,p⟩ := factor_word c l u
    have small (z : List G) (lt : z.toFinset ⊂ l.toFinset) (m : ℕ) (_ : 0 < m) :
        IsIntegral ℤ (LinearMap.trace ℂ V ((ρ z.prod)^m)) := by
      obtain ⟨w,sub,eq⟩ := power_word z m
      rw [← map_pow,← eq]
      apply ih w.toFinset (Finset.ssubset_of_subset_of_ssubset sub lt) w _ rfl
      exact fun g hg => hl g (List.mem_toFinset.mp (lt.1 (sub (List.mem_toFinset.mpr hg))))
    have com : Commute x.prod y.prod := Commute.list_prod_left _ _ fun a ha =>
      Commute.list_prod_right _ _ fun b hb => c a (hx (List.mem_toFinset.mpr ha))
        b (hy (List.mem_toFinset.mpr hb))
    rw [p,map_mul ρ]
    exact integral_commuting_product _ _ (com.map ρ)
      (small x (Finset.ssubset_of_subset_of_ssubset hx ha))
      (small y (Finset.ssubset_of_subset_of_ssubset hy hb))

end CatLib.Frobenius.Constituent
