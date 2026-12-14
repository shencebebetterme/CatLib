module

public import CatLib.Modular.WZW.TypeCKernel

/-! # The symplectic vector kernel is palindromic

The inverse pairs of vector letters give palindromic quadratic factors,
so only the elementary characters of degrees zero through n are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open Polynomial Finset
open scoped Classical

private theorem quadratic_reflect {x : ℂ} (hx : x ≠ 0) :
    (quadratic x).natDegree ≤ 2 ∧ (quadratic x).reflect 2 = quadratic x := by
  rw [quadratic_eq hx]
  constructor
  · apply (natDegree_add_le ..).trans
    refine max_le ((natDegree_add_le ..).trans ?_) ?_
    · exact max_le (by simp) ((natDegree_mul_le).trans (by simp))
    · simp
  · have e : (X : ℂ[X]).reflect 2 = X := by
      simpa [revAt_le (show 1 ≤ 2 by decide)] using reflect_monomial 2 1 (R := ℂ)
    rw [mul_comm X, reflect_add, reflect_add, reflect_one, reflect_C_mul, e,
      reflect_monomial, revAt_le le_rfl, tsub_self, pow_zero]
    ring

private theorem prod_reflect {ι : Type*} (f : ι → ℂ) (hf : ∀ i, f i ≠ 0) (s : Finset ι) :
    let p := ∏ i ∈ s, quadratic (f i)
    p.natDegree ≤ 2*s.card ∧ p.reflect (2*s.card) = p := by
  induction s using Finset.induction_on with
  | empty => simp [reflect_one]
  | @insert i s hi ih =>
    obtain ⟨h,e⟩ := quadratic_reflect (hf i)
    obtain ⟨hs,es⟩ := ih
    dsimp only
    rw [prod_insert hi, card_insert_of_notMem hi, mul_add, mul_one, add_comm (2*s.card)]
    exact ⟨natDegree_mul_le.trans (add_le_add h hs),by rw [reflect_mul _ _ h hs,e,es]⟩

variable {n : ℕ} (hn : 2 ≤ n) (k : ℕ)

theorem poly_reflect (b : Fin n → ℕ) :
    (poly hn k b).natDegree ≤ 2*n ∧ (poly hn k b).reflect (2*n) = poly hn k b := by
  simpa only [poly,card_univ,Fintype.card_fin] using
    prod_reflect (letter hn k b) (letter_ne_zero hn k b) univ

theorem elementary_symm (b : Fin n → ℕ) (i : ℕ) (hi : i ≤ 2*n) :
    elementary hn k b i = elementary hn k b (2*n-i) := by
  unfold elementary
  conv_lhs => rw [← (poly_reflect hn k b).2, coeff_reflect, revAt_le hi]

theorem kernel_mem (z : ℂ) :
    (fun b => kernel hn k b z) ∈ Submodule.span ℂ
      (Set.range (fun m : Fin (n+1) => fun b => elementary hn k b m.val)) := by
  let E (m : ℕ) := fun b => elementary hn k b m
  have he : (fun b => kernel hn k b z) = ∑ m ∈ range (2*n+1), z^m • E m := by
    funext b
    rw [← eval_poly, eval_eq_sum_range' (Nat.lt_succ_of_le (poly_reflect hn k b).1),
      Finset.sum_apply]
    exact sum_congr rfl fun m _ => mul_comm _ _
  rw [he]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have h := mem_range.mp hm
  by_cases h' : m ≤ n
  · exact ⟨⟨m,by omega⟩,rfl⟩
  exact ⟨⟨2*n-m,by omega⟩,funext fun b => (elementary_symm hn k b m (by omega)).symm⟩

end CatLib.WZW.TypeC
