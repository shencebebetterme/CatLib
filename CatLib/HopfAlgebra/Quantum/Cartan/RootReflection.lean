/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.FiniteType

@[expose] public section
namespace CatLib.QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

section
variable [DecidableEq I]

/-- The simple roots are roots. -/
theorem single_mem_roots (i : I) : Pi.single i 1 ∈ C.roots :=
  ⟨_, ⟨i, Pi.single_eq_same i 1, fun _ hj => Pi.single_eq_of_ne hj 1⟩,
    Relation.ReflTransGen.refl⟩

/-- The reflection `β ↦ β - ⟨β, α_i^∨⟩ α_i` of the root lattice, in root lattice
coordinates. -/
def rootReflection (i : I) (β : I → ℤ) : I → ℤ :=
  β - C.toWeight β i • Pi.single i 1

/-- The weight of a reflected root lattice element is the reflected weight. -/
theorem toWeight_rootReflection (i : I) (β : I → ℤ) :
    C.toWeight (C.rootReflection i β) = C.simpleReflection i (C.toWeight β) := by
  rw [rootReflection, toWeight_sub, toWeight_smul, toWeight_single, simpleReflection]

/-- The roots are stable under the reflections of the root lattice. -/
theorem rootReflection_mem_roots (i : I) {β : I → ℤ} (hβ : β ∈ C.roots) :
    C.rootReflection i β ∈ C.roots := by
  obtain ⟨α, hα, hαβ⟩ := hβ
  exact ⟨α, hα, hαβ.tail ⟨i, by simp [rootReflection], fun j hj => by simp [rootReflection, hj]⟩⟩

/-- Induction on the roots: a property of the simple roots that is stable under the reflections
of the root lattice holds for every root. -/
theorem roots_induction {P : (I → ℤ) → Prop} (hsimple : ∀ i, P (Pi.single i 1))
    (hstable : ∀ i, ∀ β ∈ C.roots, P β → P (C.rootReflection i β)) {β : I → ℤ}
    (hβ : β ∈ C.roots) : P β := by
  obtain ⟨α, ⟨i, hi, h⟩, hαβ⟩ := hβ
  have key : α ∈ C.roots ∧ P α := by
    have hα : α = Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj
        rw [hi, Pi.single_eq_same]
      · rw [h j hj, Pi.single_eq_of_ne hj]
    exact hα ▸ ⟨C.single_mem_roots i, hsimple i⟩
  suffices hk : β ∈ C.roots ∧ P β from hk.2
  induction hαβ with
  | refl => exact key
  | @tail β γ _ hβγ ih =>
    obtain ⟨k, hk, hk'⟩ := hβγ
    have hγ : γ = C.rootReflection k β := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [rootReflection, hk]
      · simp [rootReflection, hj, hk' j hj]
    exact hγ ▸ ⟨C.rootReflection_mem_roots k ih.1, hstable k β ih.1 ih.2⟩

/-- The pairing of a reflected element of the root lattice with a weight is the pairing of the
element with the reflected weight. -/
theorem form_rootReflection (i : I) (β x : I → ℤ) :
    C.form (C.rootReflection i β) x = C.form β (C.simpleReflection i x) := by
  have h : C.form β (C.simpleRoot i) = C.d i * C.toWeight β i := by
    rw [← toWeight_single, form_toWeight_comm, form_single_left]
  rw [rootReflection, form_sub_left, form_smul_left, form_single_left, simpleReflection,
    form_sub_right, form_smul_right, h]
  ring

/-- The pairing of a weight with the coroot of a simple root is the coordinate of the weight:
`⟨x, α_i^∨⟩ = x i`. -/
theorem corootPairing_single_left (i : I) (x : I → ℤ) :
    C.corootPairing (Pi.single i 1) x = x i := by
  rw [corootPairing, rootNorm_single, form_single_left, ← mul_assoc]
  have hd : (2 * (C.d i : ℤ)) ≠ 0 := by
    have := C.pos i
    positivity
  exact Int.mul_ediv_cancel_left _ hd

end

/-! ### Square lengths of roots -/

/-- The reflection `β ↦ β - ⟨β, α_i^∨⟩ α_i` of the root lattice preserves the square length. -/
theorem rootNorm_rootReflection [DecidableEq I] (i : I) (β : I → ℤ) :
    C.rootNorm (C.rootReflection i β) = C.rootNorm β := by
  rw [rootReflection, rootNorm_sub, rootNorm_smul, rootNorm_single, toWeight_smul,
    form_smul_right, form_toWeight_comm, form_single_left]
  ring


/-- A root has the square length `2 d i` of a simple root `α_i`, and `d i` divides its form with
every weight. -/
theorem exists_rootNorm_eq_and_dvd_form {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ i, C.rootNorm β = 2 * C.d i ∧ ∀ x, (C.d i : ℤ) ∣ C.form β x := by
  classical
  refine C.roots_induction (P := fun β => ∃ i, C.rootNorm β = 2 * C.d i ∧
    ∀ x, (C.d i : ℤ) ∣ C.form β x) (fun i => ⟨i, C.rootNorm_single i, fun x => ?_⟩)
    (fun k β _ => ?_) hβ
  · rw [form_single_left]
    exact dvd_mul_right _ _
  · rintro ⟨i, hnorm, hdvd⟩
    refine ⟨i, by rw [rootNorm_rootReflection, hnorm], fun x => ?_⟩
    rw [rootReflection, form_sub_left, form_smul_left, form_single_left]
    refine dvd_sub (hdvd x) ?_
    have h := hdvd (C.toWeight (Pi.single k 1))
    rw [form_toWeight_comm, form_single_left] at h
    calc (C.d i : ℤ) ∣ C.d k * C.toWeight β k := h
      _ ∣ C.toWeight β k * (C.d k * x k) := ⟨x k, by ring⟩

/-- The square length of a root is positive. -/
theorem rootNorm_pos_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) : 0 < C.rootNorm β := by
  obtain ⟨i, h, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  rw [h]
  have := C.pos i
  positivity

/-- The pairing of a weight with the coroot of a root is an exact quotient:
`⟨x, β^∨⟩ (β, β) = 2 (β, x)`. -/
theorem corootPairing_mul_rootNorm {β : I → ℤ} (hβ : β ∈ C.roots) (x : I → ℤ) :
    C.corootPairing β x * C.rootNorm β = 2 * C.form β x := by
  obtain ⟨i, h, hdvd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  rw [corootPairing, h]
  exact Int.ediv_mul_cancel (mul_dvd_mul_left 2 (hdvd x))

/-- A root has the same norm as a simple root. -/
theorem exists_rootNorm_eq_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ i, C.rootNorm β = 2 * C.d i := by
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  exact ⟨i, hi⟩

omit [Fintype I] in
/-- A Cartan integer `a i j` vanishes exactly when `a j i` does. -/
theorem zero_iff (i j : I) : C.A i j = 0 ↔ C.A j i = 0 := by
  have hi : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.pos i).ne'
  have hj : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.pos j).ne'
  have h := C.symm i j
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hj
  · intro h0
    rw [h0, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hi

variable {C}

theorem ne_zero_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) : β ≠ 0 := by
  rintro rfl
  simpa [rootNorm_zero] using C.rootNorm_pos_of_mem_roots hβ

/-- In finite type, all roots lie in the norm ball bounded by the sum of the squared
lengths of the simple roots. -/
theorem IsFiniteType.finite_roots (hC : C.IsFiniteType) : C.roots.Finite := by
  refine (hC.finite_setOf_rootNorm_le_const (∑ i, 2 * (C.d i : ℤ))).subset ?_
  intro β hβ
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  exact hi.le.trans (Finset.single_le_sum (f := fun i => 2 * (C.d i : ℤ))
    (fun j _ => by positivity) (Finset.mem_univ i))

section
variable [DecidableEq I]

variable (C) in
/-- The reflections of the root lattice are additive. -/
theorem rootReflection_add (i : I) (β γ : I → ℤ) :
    C.rootReflection i (β + γ) = C.rootReflection i β + C.rootReflection i γ := by
  simp only [rootReflection, toWeight_add, Pi.add_apply, add_smul]
  abel

variable (C) in
/-- The reflections of the root lattice commute with finite sums. -/
theorem rootReflection_sum (i : I) {ι : Type*} (s : Finset ι) (f : ι → I → ℤ) :
    C.rootReflection i (∑ a ∈ s, f a) = ∑ a ∈ s, C.rootReflection i (f a) :=
  map_sum (AddMonoidHom.mk' (C.rootReflection i) (C.rootReflection_add i)) f s

variable (C) in
/-- The reflections of the root lattice are involutions. -/
theorem rootReflection_rootReflection (i : I) (β : I → ℤ) :
    C.rootReflection i (C.rootReflection i β) = β := by
  have h : C.toWeight (C.rootReflection i β) i = -C.toWeight β i := by
    rw [toWeight_rootReflection]
    simp only [simpleReflection, simpleRoot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      C.diag]
    ring
  conv_lhs => rw [rootReflection, h]
  rw [rootReflection, neg_smul]
  abel

variable (C) in
/-- The reflection `s_i` sends the simple root `α_i` to its opposite. -/
theorem rootReflection_single (i : I) :
    C.rootReflection i (Pi.single i 1) = -Pi.single i 1 := by
  have h : C.toWeight (Pi.single i 1) i = 2 := by
    rw [toWeight_single]
    exact C.diag i
  rw [rootReflection, h, two_smul]
  abel

end

end CatLib.QuantumGroup.CartanDatum
