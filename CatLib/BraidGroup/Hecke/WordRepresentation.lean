/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.WordOperators
public import CatLib.BraidGroup.Hecke.Rank

@[expose] public section
/-! # The Hecke algebra on words in a linearly ordered alphabet

A repeated letter may transform by either eigenvalue. Words with no repeated
letters have a faithful orbit, by the rank formula for the Hecke algebra.
-/

namespace CatLib.HeckeAlgebra
namespace WordOperators

section Operators
variable {R : Type*} [CommRing R] {I : Type*} [LinearOrder I] {P : Type*} [DecidableEq P]

/-- The quadratic relation of the exchange operators. -/
theorem op_quadratic (q s : R) (c : I → R) (hs : s * s = q)
    (hc : ∀ i, c i * c i = (q - 1) * c i + q) (u v : P) :
    op q s c u v ∘ₗ op q s c u v = (q - 1) • op q s c u v + q • LinearMap.id := by
  apply hom_ext_bas
  intro f
  subst hs
  simp only [LinearMap.comp_apply, op_bas, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, comp_swap_swap]
  rcases lt_trichotomy (f u) (f v) with h | h | h
  · simp only [alpha_of_lt _ _ h, alpha_of_gt _ _ h, beta_of_ne _ h.ne, beta_of_ne _ h.ne']
    module
  · rw [h]
    simp only [alpha_self, beta_self]
    have := hc (f v)
    linear_combination (norm := module) this • bas f
  · simp only [alpha_of_lt _ _ h, alpha_of_gt _ _ h, beta_of_ne _ h.ne, beta_of_ne _ h.ne']
    module

/-- Exchange operators at two disjoint pairs of positions commute. -/
theorem op_comm (q s : R) (c : I → R) {u v w x : P} (hwu : w ≠ u) (hwv : w ≠ v) (hxu : x ≠ u)
    (hxv : x ≠ v) :
    op q s c u v ∘ₗ op q s c w x = op q s c w x ∘ₗ op q s c u v := by
  apply hom_ext_bas
  intro f
  simp only [LinearMap.comp_apply, op_bas, map_add, map_smul, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne hwu hwv, Equiv.swap_apply_of_ne_of_ne hxu hxv,
    Equiv.swap_apply_of_ne_of_ne hwu.symm hxu.symm, Equiv.swap_apply_of_ne_of_ne hwv.symm hxv.symm,
    comp_swap_comm f hwu hwv hxu hxv]
  module

/-- The exchange operator at the first two of three distinct positions, on a word whose letters
at these positions are given. -/
theorem op_left_put (q s : R) (c : I → R) (f : P → I) {u v : P} (huv : u ≠ v) (w : P)
    (x y z : I) :
    op q s c u v (bas (put f u v w x y z)) =
      alpha q c x y • bas (put f u v w x y z) + beta s x y • bas (put f u v w y x z) := by
  rw [op_bas, put_swap_left f huv]
  simp [put, huv.symm]

/-- The exchange operator at the last two of three distinct positions, on a word whose letters
at these positions are given. -/
theorem op_right_put (q s : R) (c : I → R) (f : P → I) {u v w : P} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (x y z : I) :
    op q s c v w (bas (put f u v w x y z)) =
      alpha q c y z • bas (put f u v w x y z) + beta s y z • bas (put f u v w x z y) := by
  rw [op_bas, put_swap_right f huv huw hvw]
  simp [put, huv.symm, huw.symm, hvw.symm]

/-- The braid relation of the exchange operators at three distinct positions. -/
theorem op_braid (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {u v w : P} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    op q s c u v ∘ₗ op q s c v w ∘ₗ op q s c u v =
      op q s c v w ∘ₗ op q s c u v ∘ₗ op q s c v w := by
  apply hom_ext_bas
  intro f
  subst hs
  rw [← put_self f u v w]
  generalize f u = x
  generalize f v = y
  generalize f w = z
  simp only [LinearMap.comp_apply, op_left_put _ _ _ _ huv, op_right_put _ _ _ _ huv huw hvw,
    map_add, map_smul]
  rcases lt_trichotomy x y with h1 | h1 | h1 <;> rcases lt_trichotomy y z with h2 | h2 | h2 <;>
    rcases lt_trichotomy x z with h3 | h3 | h3
  all_goals first
    | (exfalso; order)
    | (simp only [alpha_self, beta_self, alpha_of_lt, alpha_of_gt, beta_of_lt, beta_of_gt, *]
       module)
    | (rcases hc x with hx | hx <;> rcases hc y with hy | hy <;> rcases hc z with hz | hz <;>
       subst_vars <;>
       simp only [alpha_self, beta_self, alpha_of_lt, alpha_of_gt, beta_of_lt, beta_of_gt, *] <;>
       module)

end Operators

section Representation

variable {R : Type*} [CommRing R] {I : Type*} [LinearOrder I]

/-- The quadratic relation for the operator attached to a generator, in the endomorphism
algebra. -/
theorem gen_quadratic (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} (i : Fin (n - 1)) :
    (op q s c (posL i) (posR i) : Module.End R ((Fin n → I) →₀ R)) * op q s c (posL i) (posR i) =
      (q - 1) • op q s c (posL i) (posR i) + algebraMap R _ q := by
  rw [Module.algebraMap_end_eq_smul_id, Module.End.mul_eq_comp]
  refine op_quadratic q s c hs (fun a => ?_) _ _
  rcases hc a with h | h <;> rw [h] <;> ring

/-- The braid relation for the operators attached to two neighbouring generators, in the
endomorphism algebra. -/
theorem gen_braid (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} (i j : Fin (n - 1)) (hij : j.val = Nat.succ i.val) :
    (op q s c (posL i) (posR i) : Module.End R ((Fin n → I) →₀ R)) * op q s c (posL j) (posR j) *
        op q s c (posL i) (posR i) =
      op q s c (posL j) (posR j) * op q s c (posL i) (posR i) * op q s c (posL j) (posR j) := by
  have h1 : posL i ≠ posR i := by simp [posL, posR, Fin.ext_iff]
  have h2 : posL i ≠ posR j := by simp [posL, posR, Fin.ext_iff]; omega
  have h3 : posR i ≠ posR j := by simp [posR, Fin.ext_iff]; omega
  have h4 : posL j = posR i := by simp [posL, posR, Fin.ext_iff]; omega
  rw [h4, Module.End.mul_eq_comp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
  exact op_braid q s c hs hc h1 h2 h3

/-- The operators attached to two distant generators commute, in the endomorphism algebra. -/
theorem gen_comm (q s : R) (c : I → R) {n : ℕ} (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    (op q s c (posL i) (posR i) : Module.End R ((Fin n → I) →₀ R)) * op q s c (posL j) (posR j) =
      op q s c (posL j) (posR j) * op q s c (posL i) (posR i) := by
  have h1 : posL j ≠ posL i := by simp [posL, Fin.ext_iff]; omega
  have h2 : posL j ≠ posR i := by simp [posL, posR, Fin.ext_iff]; omega
  have h3 : posR j ≠ posL i := by simp [posL, posR, Fin.ext_iff]; omega
  have h4 : posR j ≠ posR i := by simp [posR, Fin.ext_iff]; omega
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  exact op_comm q s c h1 h2 h3 h4

/-- The representation of the Hecke algebra with parameter `q = s * s` on the free module on
words of length `n`: the `i`-th generator acts by the exchange operator at the positions `i`,
`i + 1`. -/
noncomputable def rep (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    (n : ℕ) : HeckeAlgebra R (q - 1) q n →ₐ[R] Module.End R ((Fin n → I) →₀ R) :=
  lift (q - 1) q (fun i => op q s c (posL i) (posR i)) (gen_quadratic q s c hs hc)
    (gen_braid q s c hs hc) (gen_comm q s c)

/-- The representation sends a generator to the exchange operator at its two strands. -/
theorem rep_T (q s : R) (c : I → R) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1) {n : ℕ}
    (i : Fin (n - 1)) : rep q s c hs hc n (T (q - 1) q i) = op q s c (posL i) (posR i) :=
  lift_T _ _ _ _ _ _ i

end Representation

section Faithful

variable {K : Type*} [Field K] {I : Type*} [LinearOrder I]

/-- The orbit map of a word under the tensor-space representation. -/
noncomputable def orbit (q s : K) (c : I → K) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} (f₀ : Fin n → I) : HeckeAlgebra K (q - 1) q n →ₗ[K] ((Fin n → I) →₀ K) :=
  (LinearMap.applyₗ (bas f₀)).comp (rep q s c hs hc n).toLinearMap

/-- The value of the orbit map. -/
theorem orbit_apply (q s : K) (c : I → K) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    {n : ℕ} (f₀ : Fin n → I) (x : HeckeAlgebra K (q - 1) q n) :
    orbit q s c hs hc f₀ x = rep q s c hs hc n x (bas f₀) := rfl

/-- The orbit of a word with distinct letters contains the basis vectors of all its
rearrangements. -/
theorem bas_comp_mem_range_orbit (q s : K) (c : I → K) (hs : s * s = q)
    (hc : ∀ i, c i = q ∨ c i = -1) (hs0 : s ≠ 0) {n : ℕ} (f₀ : Fin n → I)
    (hf₀ : Function.Injective f₀) (π : Equiv.Perm (Fin n)) :
    bas (f₀ ∘ π) ∈ LinearMap.range (orbit q s c hs hc f₀) := by
  cases n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [orbit_apply, map_one, Module.End.one_apply]
    congr 1
    funext u
    exact u.elim0
  | succ m =>
    induction π using Submonoid.induction_of_closure_eq_top_right
      (Equiv.Perm.mclosure_swap_castSucc_succ m) with
    | one =>
      refine ⟨1, ?_⟩
      rw [orbit_apply, map_one, Module.End.one_apply]
      rfl
    | mul_right π σ hσ ih =>
      obtain ⟨i, rfl⟩ := hσ
      obtain ⟨x, hx⟩ := ih
      have hne : (f₀ ∘ π) i.castSucc ≠ (f₀ ∘ π) i.succ := by
        intro h
        have := π.injective (hf₀ h)
        exact (Fin.castSucc_lt_succ (i := i)).ne this
      have hL : (posL (n := m + 1) i : Fin (m + 1)) = i.castSucc := rfl
      have hR : (posR (n := m + 1) i : Fin (m + 1)) = i.succ := rfl
      refine ⟨s⁻¹ • (T (q - 1) q (n := m + 1) i * x -
        alpha q c ((f₀ ∘ π) i.castSucc) ((f₀ ∘ π) i.succ) • x), ?_⟩
      rw [map_smul, map_sub, map_smul, orbit_apply, orbit_apply, map_mul, rep_T,
        Module.End.mul_apply, ← orbit_apply, hx, op_bas, hL, hR, beta_of_ne s hne,
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tensor-space representation of the Hecke algebra over a field is faithful on the basis
vector of any word with distinct letters. -/
theorem orbit_injective (q s : K) (c : I → K) (hs : s * s = q) (hc : ∀ i, c i = q ∨ c i = -1)
    (hs0 : s ≠ 0) {n : ℕ} (f₀ : Fin n → I) (hf₀ : Function.Injective f₀) :
    Function.Injective (orbit q s c hs hc f₀) := by
  classical
  have := HeckeAlgebra.finite K (q - 1) q n
  have hind : LinearIndependent K fun π : Equiv.Perm (Fin n) =>
      (⟨bas (f₀ ∘ π), bas_comp_mem_range_orbit q s c hs hc hs0 f₀ hf₀ π⟩ :
        LinearMap.range (orbit q s c hs hc f₀)) := by
    refine LinearIndependent.of_comp (LinearMap.range (orbit q s c hs hc f₀)).subtype ?_
    have hinj : Function.Injective fun π : Equiv.Perm (Fin n) => f₀ ∘ π := by
      intro π π' h
      ext u
      exact congrArg Fin.val (hf₀ (congrFun h u))
    exact (Finsupp.linearIndependent_single_one K (Fin n → I)).comp _ hinj
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_perm, Fintype.card_fin] at hcard
  have hrk := LinearMap.finrank_range_add_finrank_ker (orbit q s c hs hc f₀)
  rw [finrank_eq_factorial K (q - 1) q n] at hrk
  have hker : Module.finrank K (LinearMap.ker (orbit q s c hs hc f₀)) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp hker

end Faithful

end WordOperators
end CatLib.HeckeAlgebra
