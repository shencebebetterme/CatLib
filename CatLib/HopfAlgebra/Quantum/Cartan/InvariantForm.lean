/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.Realization
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Weyl invariant forms on the dual of a realization
-/

@[expose] public section

namespace CatLib.QuantumGroup

namespace Realization

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- An invariant bilinear form of a realization: a bilinear form `(γ | δ)` on the dual of `h`
whose pairing with the `i`-th simple root is `(root i | γ) = d i * γ (coroot i)`, that is
invariant under every simple reflection `γ ↦ γ - γ (coroot i) • root i`, hence under the Weyl
group that these generate, and that is symmetric and nondegenerate.

See more: berenstein-zelevinsky-quantum-cluster p.25 -/
structure InvariantForm (Rz : Realization C h) where
  /-- The bilinear form `(γ | δ)` on the dual of `h`. -/
  form : LinearMap.BilinForm ℂ (Module.Dual ℂ h)
  /-- The pairing with a simple root: `(α_i | γ) = d i * γ (coroot i)`. -/
  form_root : ∀ i γ, form (Rz.root i) γ = (C.d i : ℂ) * γ (Rz.coroot i)
  /-- The form is invariant under the simple reflections. -/
  form_reflection : ∀ i γ δ,
    form (γ - γ (Rz.coroot i) • Rz.root i) (δ - δ (Rz.coroot i) • Rz.root i) = form γ δ
  /-- The form is symmetric. -/
  isSymm : form.IsSymm
  /-- The form is nondegenerate. -/
  nondegenerate : form.Nondegenerate

open Module

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- The pairing with a simple root on the right: `(γ | α_i) = d i * γ (coroot i)`. -/
theorem form_root_right {Rz : Realization C h} (B : Rz.InvariantForm) (i : I)
    (γ : Module.Dual ℂ h) : B.form γ (Rz.root i) = (C.d i : ℂ) * γ (Rz.coroot i) := by
  rw [B.isSymm.eq, B.form_root]

/-- On the simple roots the form is the symmetrized Cartan matrix:
`(α_i | α_j) = d i * a i j`. -/
theorem form_root_root {Rz : Realization C h} (B : Rz.InvariantForm) (i j : I) :
    B.form (Rz.root i) (Rz.root j) = (C.d i : ℂ) * (C.A i j : ℂ) := by
  rw [B.form_root, Rz.root_coroot]

/-- On the simple roots the form is the pairing `i · j` of the Cartan datum. -/
theorem form_root_root_eq_pairing {Rz : Realization C h} (B : Rz.InvariantForm) (i j : I) :
    B.form (Rz.root i) (Rz.root j) = (C.pairing i j : ℂ) := by
  rw [form_root_root, CartanDatum.pairing]
  push_cast
  rfl

/-- `(α_i | α_i) = 2 * d i`. -/
theorem form_root_self {Rz : Realization C h} (B : Rz.InvariantForm) (i : I) :
    B.form (Rz.root i) (Rz.root i) = 2 * (C.d i : ℂ) := by
  rw [form_root_root, C.diag]
  push_cast
  ring

/-- A simple root is not isotropic. -/
theorem form_root_self_ne_zero {Rz : Realization C h} (B : Rz.InvariantForm) (i : I) :
    B.form (Rz.root i) (Rz.root i) ≠ 0 := by
  rw [form_root_self]
  have := C.pos i
  have h2 : (C.d i : ℂ) ≠ 0 := by exact_mod_cast this.ne'
  exact mul_ne_zero two_ne_zero h2

/-- The simple reflection is the orthogonal reflection in the simple root:
`γ - γ (coroot i) • α_i = γ - (2 * (α_i | γ) / (α_i | α_i)) • α_i`. -/
theorem reflection_eq {Rz : Realization C h} (B : Rz.InvariantForm) (i : I)
    (γ : Module.Dual ℂ h) :
    γ - γ (Rz.coroot i) • Rz.root i =
      γ - (2 * B.form (Rz.root i) γ / B.form (Rz.root i) (Rz.root i)) • Rz.root i := by
  have h2 : (C.d i : ℂ) ≠ 0 := by exact_mod_cast (C.pos i).ne'
  rw [form_root_self, B.form_root]
  congr 2
  field_simp

/-- The pairings with the simple roots do not depend on the invariant form. -/
theorem form_root_eq {Rz : Realization C h} (B B' : Rz.InvariantForm) (i : I)
    (γ : Module.Dual ℂ h) : B.form (Rz.root i) γ = B'.form (Rz.root i) γ := by
  rw [B.form_root, B'.form_root]

/-- The form is not zero, when there is a simple root at all. -/
theorem form_ne_zero [Nonempty I] {Rz : Realization C h} (B : Rz.InvariantForm) :
    B.form ≠ 0 := by
  intro h0
  obtain ⟨i⟩ := ‹Nonempty I›
  apply form_root_self_ne_zero B i
  rw [h0]
  rfl

/-- Twice an invariant form is not the form of an invariant form: the normalisation
`(α_i | α_i) = 2 * d i` is part of the notion. -/
theorem form_ne_two_smul [Nonempty I] {Rz : Realization C h} (B B' : Rz.InvariantForm) :
    B'.form ≠ (2 : ℂ) • B.form := by
  intro h0
  obtain ⟨i⟩ := ‹Nonempty I›
  have h1 := form_root_self B' i
  rw [h0, LinearMap.smul_apply, LinearMap.smul_apply, form_root_self B i] at h1
  have h2 : (C.d i : ℂ) ≠ 0 := by exact_mod_cast (C.pos i).ne'
  apply h2
  have h3 : (2 : ℂ) * (2 * (C.d i : ℂ)) = 2 * (C.d i : ℂ) := by simpa using h1
  linear_combination (1 / 2 : ℂ) * h3

end General

section Redundancy

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- A linear form that vanishes on all simple coroots is a combination of the simple roots.
This is where the dimension of a realization enters. -/
theorem exists_eq_sum_root_of_apply_coroot_eq_zero (Rz : Realization C h)
    {γ : Module.Dual ℂ h} (hγ : ∀ i, γ (Rz.coroot i) = 0) :
    ∃ c : I → ℂ, γ = ∑ j, c j • Rz.root j := by
  classical
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl
    (LinearMap.range (C.A.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin)
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := Rz.exists_linearEquiv_prod N hN
  let P : (I → ℂ) →ₗ[ℂ] N := N.projectionOnto _ hN.symm
  let φ : (I → ℂ) →ₗ[ℂ] ℂ := γ ∘ₗ Ψ.toLinearMap ∘ₗ LinearMap.inr ℂ (I → ℂ) N ∘ₗ P
  have hφ : ∀ w : I → ℂ, φ w = ∑ j, w j * φ (Pi.single j 1) := by
    intro w
    have hw : w = ∑ j, w j • (Pi.single j (1 : ℂ) : I → ℂ) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  refine ⟨fun j => φ (Pi.single j 1), ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨⟨v, n⟩, rfl⟩ := Ψ.surjective x
  have hroot : ∀ j, Rz.root j (Ψ (v, n)) =
      ((C.A.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n) j := by
    intro j
    exact congrFun (hΨ2 v n) j
  have hP : P ((C.A.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n) = n := by
    rw [map_add]
    have h1 : P ((C.A.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v) = 0 :=
      Submodule.projectionOnto_apply_right hN.symm
        ⟨_, LinearMap.mem_range_self _ v⟩
    have h2 : P (n : I → ℂ) = n := Submodule.projectionOnto_apply_left hN.symm n
    rw [h1, h2, zero_add]
  have hsplit : γ (Ψ (v, n)) = γ (Ψ ((0 : I → ℂ), n)) := by
    have h1 : ((v, n) : (I → ℂ) × N) = (v, 0) + (0, n) := by simp
    rw [h1, map_add, map_add, hΨ1]
    have h2 : γ (Rz.corootMap v) = 0 := by
      simp [corootMap, Fintype.linearCombination_apply, map_sum, hγ]
    rw [h2, zero_add]
  rw [hsplit]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have h3 : ∑ j, φ (Pi.single j 1) * Rz.root j (Ψ (v, n)) =
      φ ((C.A.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n) := by
    rw [hφ ((C.A.map (Int.cast : ℤ → ℂ)).transpose.mulVecLin v + n)]
    exact Finset.sum_congr rfl fun j _ => by rw [hroot j, mul_comm]
  rw [h3]
  simp only [φ, LinearMap.comp_apply, hP]
  rfl

/-- A symmetric bilinear form with `(α_i | γ) = d i * γ (coroot i)` is invariant under the
simple reflections: that clause of the notion follows from the others. -/
theorem form_reflection_of_symm (Rz : Realization C h)
    (f : LinearMap.BilinForm ℂ (Module.Dual ℂ h)) (hsymm : f.IsSymm)
    (hroot : ∀ i γ, f (Rz.root i) γ = (C.d i : ℂ) * γ (Rz.coroot i)) (i : I)
    (γ δ : Module.Dual ℂ h) :
    f (γ - γ (Rz.coroot i) • Rz.root i) (δ - δ (Rz.coroot i) • Rz.root i) = f γ δ := by
  have h1 : f γ (Rz.root i) = (C.d i : ℂ) * γ (Rz.coroot i) := by rw [hsymm.eq, hroot]
  have h2 : Rz.root i (Rz.coroot i) = 2 := Rz.root_apply_coroot_self i
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hroot,
    h1, h2]
  ring

/-- A symmetric bilinear form with `(α_i | γ) = d i * γ (coroot i)` is nondegenerate: that
clause of the notion follows from the others, by the dimension of a realization. -/
theorem nondegenerate_of_symm (Rz : Realization C h)
    (f : LinearMap.BilinForm ℂ (Module.Dual ℂ h)) (hsymm : f.IsSymm)
    (hroot : ∀ i γ, f (Rz.root i) γ = (C.d i : ℂ) * γ (Rz.coroot i)) : f.Nondegenerate := by
  have hfd := Rz.finiteDimensional
  rw [LinearMap.BilinForm.Nondegenerate, hsymm.isRefl.nondegenerate_iff_separatingLeft]
  intro γ hγ
  have hd : ∀ i, (C.d i : ℂ) ≠ 0 := fun i => by exact_mod_cast (C.pos i).ne'
  have hγ0 : ∀ i, γ (Rz.coroot i) = 0 := by
    intro i
    have h1 := hγ (Rz.root i)
    rw [hsymm.eq, hroot] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hd i)
  obtain ⟨c, rfl⟩ := exists_eq_sum_root_of_apply_coroot_eq_zero Rz hγ0
  have hzero : ∑ j, (c j * (C.d j : ℂ)) • Rz.coroot j = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro δ
    have h1 := hγ δ
    rw [map_sum, LinearMap.sum_apply] at h1
    rw [map_sum, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, hroot, smul_eq_mul, smul_eq_mul]
    ring
  have hc := Fintype.linearIndependent_iff.mp Rz.linearIndependent_coroot _ hzero
  have hc0 : ∀ j, c j = 0 := fun j => (mul_eq_zero.mp (hc j)).resolve_right (hd j)
  simp [hc0]

/-- The invariant form with a given symmetric bilinear form `f` such that
`f (α_i) γ = d i * γ (coroot i)`. -/
noncomputable def ofSymm (Rz : Realization C h) (f : LinearMap.BilinForm ℂ (Module.Dual ℂ h))
    (hsymm : f.IsSymm) (hroot : ∀ i γ, f (Rz.root i) γ = (C.d i : ℂ) * γ (Rz.coroot i)) :
    Rz.InvariantForm where
  form := f
  isSymm := hsymm
  nondegenerate := nondegenerate_of_symm Rz f hsymm hroot
  form_reflection := form_reflection_of_symm Rz f hsymm hroot
  form_root := hroot

end Redundancy

section Existence

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- **Existence of invariant forms** (Kac, Infinite dimensional Lie algebras, Theorem 2.2).
Every realization has an invariant form.  With coordinates `g` on the dual of `h` such that
`g (α_j)` is the `j`-th coordinate vector, one such form is
`(γ | δ) = ∑ i, d i * (g γ i * δ (coroot i) + γ (coroot i) * g δ i)
  - ∑ i j, d i * a i j * g γ i * g δ j`. -/
theorem nonempty_invariantForm (Rz : Realization C h) : Nonempty Rz.InvariantForm := by
  classical
  have hinj : LinearMap.ker (Fintype.linearCombination ℂ Rz.root) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro v w hvw
    have h0 : ∑ j, (v - w) j • Rz.root j = 0 := by
      have h1 : Fintype.linearCombination ℂ Rz.root (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      simpa [Fintype.linearCombination_apply] using h1
    have := Fintype.linearIndependent_iff.mp Rz.linearIndependent_root (v - w) h0
    ext i
    exact sub_eq_zero.mp (this i)
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℂ Rz.root).exists_leftInverse_of_injective hinj
  have hgr : ∀ j, g (Rz.root j) = Pi.single j 1 := by
    intro j
    have h1 := LinearMap.congr_fun hg (Pi.single j 1)
    simpa [Fintype.linearCombination_apply, Pi.single_apply] using h1
  let G : I → Module.Dual ℂ (Module.Dual ℂ h) := fun i => LinearMap.proj i ∘ₗ g
  let E : I → Module.Dual ℂ (Module.Dual ℂ h) := fun i => Module.Dual.eval ℂ h (Rz.coroot i)
  let f : LinearMap.BilinForm ℂ (Module.Dual ℂ h) :=
    ∑ i, (C.d i : ℂ) • (LinearMap.BilinForm.linMulLin (G i) (E i) +
        LinearMap.BilinForm.linMulLin (E i) (G i)) -
      ∑ i, ∑ j, ((C.d i : ℂ) * (C.A i j : ℂ)) • LinearMap.BilinForm.linMulLin (G i) (G j)
  have hf : ∀ γ δ : Module.Dual ℂ h, f γ δ =
      ∑ i, (C.d i : ℂ) * (g γ i * δ (Rz.coroot i) + γ (Rz.coroot i) * g δ i) -
        ∑ i, ∑ j, (C.d i : ℂ) * (C.A i j : ℂ) * (g γ i * g δ j) := by
    intro γ δ
    simp only [f, G, E, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.BilinForm.linMulLin_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Module.Dual.eval_apply, smul_eq_mul]
  have hsymm : ∀ i j : I, (C.d j : ℂ) * (C.A j i : ℂ) = (C.d i : ℂ) * (C.A i j : ℂ) :=
    fun i j => by exact_mod_cast C.symm j i
  refine ⟨ofSymm Rz f ⟨fun γ δ => ?_⟩ fun k γ => ?_⟩
  · rw [hf, hf]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm i j]
      ring
  · rw [hf, hgr]
    have h1 : ∑ i, (C.d i : ℂ) * ((Pi.single k (1 : ℂ) : I → ℂ) i * γ (Rz.coroot i) +
        Rz.root k (Rz.coroot i) * g γ i) =
        (C.d k : ℂ) * γ (Rz.coroot k) + ∑ i, (C.d i : ℂ) * (C.A i k : ℂ) * g γ i := by
      simp only [mul_add, Finset.sum_add_distrib, Rz.root_coroot]
      congr 1
      · simp [Pi.single_apply]
      · exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, ∑ j, (C.d i : ℂ) * (C.A i j : ℂ) *
        ((Pi.single k (1 : ℂ) : I → ℂ) i * g γ j) =
        ∑ j, (C.d k : ℂ) * (C.A k j : ℂ) * g γ j := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [h1, h2]
    have h3 : ∑ i, (C.d i : ℂ) * (C.A i k : ℂ) * g γ i =
        ∑ j, (C.d k : ℂ) * (C.A k j : ℂ) * g γ j :=
      Finset.sum_congr rfl fun i _ => by rw [hsymm k i]
    rw [h3]
    ring

end Existence

section Uniqueness

variable {I : Type*} [Fintype I] {C : CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]

/-- For a nonsingular Cartan matrix (finite type) the simple roots span the dual of `h`, so
the invariant form is unique. -/
theorem form_eq_of_det_ne_zero [DecidableEq I] {Rz : Realization C h}
    (hdet : (C.A.map (Int.cast : ℤ → ℂ)).det ≠ 0) (B B' : Rz.InvariantForm) :
    B.form = B'.form := by
  have hfd := Rz.finiteDimensional
  have hdim : Fintype.card I = Module.finrank ℂ (Module.Dual ℂ h) := by
    rw [Subspace.dual_finrank_eq, Rz.finrank_eq_card_of_det_ne_zero hdet]
  have hspan : Submodule.span ℂ (Set.range Rz.root) = ⊤ :=
    Rz.linearIndependent_root.span_eq_top_of_card_eq_finrank' hdim
  apply LinearMap.ext_on_range hspan
  intro i
  apply LinearMap.ext
  intro γ
  exact form_root_eq B B' i γ

end Uniqueness

end Realization

end CatLib.QuantumGroup
