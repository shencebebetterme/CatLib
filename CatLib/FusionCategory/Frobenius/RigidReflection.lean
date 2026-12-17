/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:19:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReflectionDrop

/-! # Integral traces for rigid triples in arbitrary dimension

Choose eigenvalues of largest geometric multiplicity, normalize two
to one and reflect. Strict rigidity supplies the dimension drop.
The argument applies also to nonsemisimple local monodromies.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reflection
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem mult_scale (A : End ℂ V) (c : ℂ) {z : ℂ} (nz : z ≠ 0) :
    mult (z • A) (z*c) = mult A c := by
  have e : LinearMap.ker (z • A - (z*c) • 1) = LinearMap.ker (A - c • 1) := by
    ext v
    rw [mem_shift,mem_shift,LinearMap.smul_apply,mul_smul,smul_right_inj nz]
  unfold mult
  rw [e]

theorem simplePair.scale {A T : End ℂ V} (s : simplePair A T) {x y : ℂ}
    (nx : x ≠ 0) (ny : y ≠ 0) : simplePair (x • A) (y • T) := by
  intro M a t
  apply s
  · intro v hv
    simpa only [LinearMap.smul_apply,inv_smul_smul₀ nx] using M.smul_mem x⁻¹ (a v hv)
  · intro v hv
    simpa only [LinearMap.smul_apply,inv_smul_smul₀ ny] using M.smul_mem y⁻¹ (t v hv)

variable [FiniteDimensional ℂ V]

theorem small_scalar (small : finrank ℂ V ≤ 1) (A : End ℂ V) (a : cyclotomic A) :
    ∃ z : ℂ, IsOfFinOrder z ∧ A = z • 1 := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨1,IsOfFinOrder.one,Subsingleton.elim _ _⟩
  | inr h =>
    have d : 0 < finrank ℂ V := finrank_pos_iff.mpr h
    obtain ⟨v,hv,span⟩ := finrank_eq_one_iff'.mp (show finrank ℂ V = 1 by omega)
    obtain ⟨z,e⟩ := span (A v)
    refine ⟨z,a _ _ hv e.symm,?_⟩
    ext x
    obtain ⟨t,rfl⟩ := span x
    rw [map_smul,← e,LinearMap.smul_apply,End.one_apply,smul_comm]

theorem small_traces (small : finrank ℂ V ≤ 1) {A T : End ℂ V}
    (a : cyclotomic A) (t : cyclotomic T) : Traces (pair A T) := by
  have h : Traces (fun _ : Unit => (1 : End ℂ V)) := by
    intro l
    have e : word (fun _ : Unit => (1 : End ℂ V)) l = 1 := by
      induction l <;> simp_all only [word_nil,word_cons,one_mul]
    rw [e,LinearMap.trace_one]
    exact isIntegral_natCast _
  obtain ⟨x,hx,rfl⟩ := small_scalar small A a
  obtain ⟨y,hy,rfl⟩ := small_scalar small T t
  apply h.change
  intro i f one _
  cases i
  · change IsIntegral ℤ (f (y • 1))
    rw [map_smul,smul_eq_mul]
    exact (root_integral hy).mul one
  · change IsIntegral ℤ (f (x • 1))
    rw [map_smul,smul_eq_mul]
    exact (root_integral hx).mul one

private theorem step {A B : End ℂ V} (big : 1 < finrank ℂ V)
    (a : cyclotomic A) (b : cyclotomic B) (c : cyclotomic (A*B))
    (s : simplePair A (A*B)) (r : rigid A B (A*B))
    (ih : ∀ m < finrank ℂ V, Statement m) : Traces (pair A (A*B)) := by
  have : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℂ V)
  obtain ⟨x,hx,ax⟩ := large_eigen a
  obtain ⟨y,hy,by'⟩ := large_eigen b
  obtain ⟨z,hz,cz⟩ := large_eigen c
  have ex : finrank ℂ V < mult A x + mult B y + mult (A*B) z := by
    apply Nat.lt_of_mul_lt_mul_left (a := finrank ℂ V)
    rw [mul_add,mul_add,← pow_two]
    exact lt_of_lt_of_le r (Nat.add_le_add (Nat.add_le_add ax by') cz)
  let u := x⁻¹
  let v := y⁻¹
  have hu : IsOfFinOrder u := root_inv hx
  have hv : IsOfFinOrder v := root_inv hy
  have huv := hu.mul hv
  have prod : (u • A) * (v • B) = (u*v) • (A*B) := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  have tr : Traces (pair (u • A) ((u • A) * (v • B))) := by
    apply normalized big (a.scale hu) (b.scale hv) _ _ _ (huv.mul hz) _ ih
    · rw [prod]; exact c.scale huv
    · rw [prod]; exact s.scale (root_ne hu) (root_ne huv)
    · unfold rigid
      rw [prod,cent_scale _ (root_ne hu),cent_scale _ (root_ne hv),cent_scale _ (root_ne huv)]
      exact r
    · have e := mult_scale A x (root_ne hu)
      have f := mult_scale B y (root_ne hv)
      rw [show u*x = 1 from inv_mul_cancel₀ (root_ne hx)] at e
      rw [show v*y = 1 from inv_mul_cancel₀ (root_ne hy)] at f
      rwa [prod,e,f,mult_scale _ _ (root_ne huv)]
  rw [prod] at tr
  simpa only [inv_smul_smul₀ (root_ne hu),inv_smul_smul₀ (root_ne huv)] using
    tr.scale (root_inv hu) (root_inv huv)

private theorem all_dimensions (n : ℕ) : Statement n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ _ e A B a b c s r
    subst n
    by_cases small : finrank ℂ U ≤ 1
    · exact small_traces small a c
    exact step (lt_of_not_ge small) a b c s r ih

/-- The integral character criterion for a rigid, irreducible triple. -/
theorem integral_traces {A B : End ℂ V}
    (a : cyclotomic A) (b : cyclotomic B) (c : cyclotomic (A*B))
    (s : simplePair A (A*B)) (r : rigid A B (A*B)) : Traces (pair A (A*B)) :=
  all_dimensions _ rfl A B a b c s r

end CatLib.Frobenius.Reflection
