/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.RootReflection

@[expose] public section
namespace CatLib.QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

section Reflection

variable [DecidableEq I]

variable (C) in
/-- The reflections of the root lattice commute with the integer multiples. -/
theorem rootReflection_smul (i : I) (m : ℤ) (β : I → ℤ) :
    C.rootReflection i (m • β) = m • C.rootReflection i β := by
  funext j
  simp only [rootReflection, toWeight_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable (C) in
/-- The reflections of the root lattice commute with differences. -/
theorem rootReflection_sub (i : I) (β γ : I → ℤ) :
    C.rootReflection i (β - γ) = C.rootReflection i β - C.rootReflection i γ := by
  funext j
  simp only [rootReflection, toWeight_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable (C) in
/-- The pairing with the coroot of a reflected root is the pairing of the reflected element with
the coroot of the root. -/
theorem corootPairing_rootReflection (i : I) (β γ : I → ℤ) :
    C.corootPairing (C.rootReflection i β) (C.toWeight γ) =
      C.corootPairing β (C.toWeight (C.rootReflection i γ)) := by
  rw [corootPairing, corootPairing, rootNorm_rootReflection, form_rootReflection,
    toWeight_rootReflection]

end Reflection

/-- The reflection in a root maps roots to roots: for roots `β` and `γ` the element
`γ - ⟨γ, β^∨⟩ β` of the root lattice is a root. -/
theorem sub_corootPairing_smul_mem_roots {β γ : I → ℤ} (hβ : β ∈ C.roots) (hγ : γ ∈ C.roots) :
    γ - C.corootPairing β (C.toWeight γ) • β ∈ C.roots := by
  classical
  refine C.roots_induction (P := fun β => ∀ γ ∈ C.roots,
    γ - C.corootPairing β (C.toWeight γ) • β ∈ C.roots) (fun i γ hγ => ?_)
    (fun i β _ h γ hγ => ?_) hβ γ hγ
  · rw [corootPairing_single_left]
    exact C.rootReflection_mem_roots i hγ
  · have h1 := C.rootReflection_mem_roots i (h _ (C.rootReflection_mem_roots i hγ))
    rw [rootReflection_sub, rootReflection_smul, rootReflection_rootReflection] at h1
    rw [corootPairing_rootReflection]
    exact h1

/-- The reflection in a root preserves the square length:
`(γ - ⟨γ, β^∨⟩ β, γ - ⟨γ, β^∨⟩ β) = (γ, γ)`. -/
theorem rootNorm_sub_corootPairing_smul {β : I → ℤ} (hβ : β ∈ C.roots) (γ : I → ℤ) :
    C.rootNorm (γ - C.corootPairing β (C.toWeight γ) • β) = C.rootNorm γ := by
  have h := C.corootPairing_mul_rootNorm hβ (C.toWeight γ)
  rw [rootNorm_sub, rootNorm_smul, toWeight_smul, form_smul_right, C.form_toWeight_comm γ β]
  rw [sq, mul_assoc _ _ (C.rootNorm β), h]
  ring

/-- The pairing of a root with its own coroot is `2`. -/
theorem corootPairing_toWeight_self {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.corootPairing β (C.toWeight β) = 2 :=
  Int.eq_of_mul_eq_mul_right (C.rootNorm_pos_of_mem_roots hβ).ne'
    (C.corootPairing_mul_rootNorm hβ (C.toWeight β))

/-- The opposite of a root is a root. -/
theorem neg_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) : -β ∈ C.roots := by
  have h := sub_corootPairing_smul_mem_roots hβ hβ
  rw [corootPairing_toWeight_self hβ, two_smul] at h
  convert h using 1
  abel

/-- Let `S` be a set of elements of the root lattice of a datum of finite type that is stable
under its own reflections: for `u`, `v` in `S` the quotient `k = 2 (u, v) / (v, v)` is an integer
and `u - k v` is in `S`.  Then the sum of two elements of `S` of negative form is in `S`, unless
it is zero. -/
theorem IsFiniteType.add_mem_of_forall_sub_smul_mem (hC : C.IsFiniteType) {S : Set (I → ℤ)}
    (hS : ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℤ,
      2 * C.form u (C.toWeight v) = k * C.rootNorm v ∧ u - k • v ∈ S)
    {u v : I → ℤ} (hu : u ∈ S) (hv : v ∈ S) (h : C.form u (C.toWeight v) < 0)
    (hne : u + v ≠ 0) : u + v ∈ S := by
  obtain ⟨p, hp, hpS⟩ := hS u hu v hv
  obtain ⟨q, hq, hqS⟩ := hS v hv u hu
  rw [C.form_toWeight_comm v u] at hq
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [form_zero_left] at h
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [toWeight_zero, form_zero_right] at h
  have hNu := hC u hu0
  have hNv := hC v hv0
  have hcs := hC.form_toWeight_sq_le u v
  have hN : 0 < C.rootNorm (u + v) := hC _ hne
  rw [rootNorm_add] at hN
  generalize C.form u (C.toWeight v) = f at h hp hq hcs hN
  generalize C.rootNorm u = a at hq hNu hcs hN
  generalize C.rootNorm v = b at hp hNv hcs hN
  have hp0 : p < 0 := by
    by_contra hp0
    have : 0 ≤ p * b := mul_nonneg (not_lt.mp hp0) hNv.le
    omega
  have hq0 : q < 0 := by
    by_contra hq0
    have : 0 ≤ q * a := mul_nonneg (not_lt.mp hq0) hNu.le
    omega
  by_cases hp1 : p = -1
  · subst hp1
    rw [neg_one_smul, sub_neg_eq_add] at hpS
    exact hpS
  by_cases hq1 : q = -1
  · subst hq1
    rw [neg_one_smul, sub_neg_eq_add, add_comm] at hqS
    exact hqS
  exfalso
  have hab : 0 < a * b := mul_pos hNu hNv
  have h4 : (p * q) * (a * b) ≤ 4 * (a * b) := by
    have : (p * q) * (a * b) = 4 * f ^ 2 := by
      have : (p * q) * (a * b) = (p * b) * (q * a) := by ring
      rw [this, ← hp, ← hq]
      ring
    rw [this]
    linarith
  have hpq : p * q ≤ 4 := le_of_mul_le_mul_right h4 hab
  have h5 : 0 ≤ (p + 2) * (q + 2) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h6 : -4 ≤ p + q := by linarith
  have hp2 : p = -2 := by omega
  have hq2 : q = -2 := by omega
  subst hp2 hq2
  omega

/-- The sum of two roots of negative form of a datum of finite type is a root, unless it is
zero. -/
theorem IsFiniteType.add_mem_roots (hC : C.IsFiniteType) {α β : I → ℤ} (hα : α ∈ C.roots)
    (hβ : β ∈ C.roots) (h : C.form α (C.toWeight β) < 0) (hne : α + β ≠ 0) :
    α + β ∈ C.roots :=
  hC.add_mem_of_forall_sub_smul_mem (fun u hu v hv => ⟨C.corootPairing v (C.toWeight u), by
    rw [C.corootPairing_mul_rootNorm hv, form_toWeight_comm],
    sub_corootPairing_smul_mem_roots hv hu⟩) hα hβ h hne

/-- The difference of two distinct roots of positive form of a datum of finite type is a
root. -/
theorem IsFiniteType.sub_mem_roots (hC : C.IsFiniteType) {α β : I → ℤ} (hα : α ∈ C.roots)
    (hβ : β ∈ C.roots) (h : 0 < C.form α (C.toWeight β)) (hne : α ≠ β) : α - β ∈ C.roots := by
  rw [sub_eq_add_neg]
  refine hC.add_mem_roots hα (neg_mem_roots hβ) ?_ ?_
  · rw [toWeight_neg, form_neg_right]
    omega
  · rwa [← sub_eq_add_neg, sub_ne_zero]

/-- At a positive coefficient of a root, deleting the coordinate leaves a
vector of positive norm unless the root was supported on that coordinate.
Coroot integrality then bounds how far the reflection can lower it. -/
private theorem IsFiniteType.reflect_sign [DecidableEq I] (hC : C.IsFiniteType)
    {β : I → ℤ} (hβ : β ∈ C.roots) (hp : 0 ≤ β) (i : I) :
    0 ≤ C.rootReflection i β ∨ C.rootReflection i β ≤ 0 := by
  by_cases h : C.toWeight β i ≤ β i
  · left
    intro j
    by_cases hj : j = i
    · subst j
      simpa [rootReflection] using sub_nonneg.mpr h
    simpa [rootReflection, hj] using hp j
  right
  have hn : 0 < β i := by
    by_contra! hn
    have hz := le_antisymm hn (hp i)
    apply h
    rw [hz, toWeight_apply]
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : j = i
    · subst j; simp [hz]
    exact mul_nonpos_of_nonneg_of_nonpos (hp j) (C.offDiag_nonpos i j (Ne.symm hj))
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.pos i
  have hv : 0 < β i * (C.d i : ℤ) := mul_pos hn hd
  have hdvd : C.rootNorm β ∣ 2 * (β i * (C.d i : ℤ)) := by
    refine ⟨C.corootPairing β (Pi.single i 1), ?_⟩
    rw [mul_comm (C.rootNorm β), corootPairing_mul_rootNorm _ hβ]
    simp [form, Pi.single_apply]
  have hle := Int.le_of_dvd (by omega) hdvd
  have hzero : β = β i • Pi.single i 1 := by
    apply sub_eq_zero.mp
    by_contra hne
    have hg := hC _ hne
    rw [rootNorm_sub, rootNorm_smul, rootNorm_single, toWeight_smul, form_smul_right,
      form_toWeight_comm, form_single_left] at hg
    have hsucc : β i + 1 ≤ C.toWeight β i := by omega
    linarith [mul_le_mul_of_nonneg_left hsucc hv.le]
  intro j
  by_cases hj : j = i
  · subst j; simpa [rootReflection] using sub_nonpos.mpr (le_of_not_ge h)
  have hz : β j = 0 := by simpa [hj] using congrFun hzero j
  simp [rootReflection, hj, hz]

/-- A finite type root has a constant sign in simple-root coordinates. -/
theorem IsFiniteType.nonneg_or_nonpos_of_mem_roots (hC : C.IsFiniteType) {β : I → ℤ}
    (hβ : β ∈ C.roots) : 0 ≤ β ∨ β ≤ 0 := by
  classical
  refine C.roots_induction (P := fun γ => 0 ≤ γ ∨ γ ≤ 0) (fun i => Or.inl ?_)
    (fun i γ hg ih => ?_) hβ
  · intro j; by_cases h : j = i <;> simp [h]
  rcases ih with hp | hn
  · exact hC.reflect_sign hg hp i
  have ht := hC.reflect_sign (neg_mem_roots hg) (neg_nonneg.mpr hn) i
  rw [show C.rootReflection i (-γ) = -C.rootReflection i γ by
    rw [rootReflection, rootReflection, toWeight_neg, Pi.neg_apply, neg_smul]; abel] at ht
  exact ht.elim (fun h => Or.inr (neg_nonneg.mp h)) (fun h => Or.inl (neg_nonpos.mp h))

end CatLib.QuantumGroup.CartanDatum
