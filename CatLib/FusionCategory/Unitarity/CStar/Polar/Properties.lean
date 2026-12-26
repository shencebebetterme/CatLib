/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.CStar.Polar.
-/
module
public import CatLib.FusionCategory.Unitarity.CStar.Decomposition.Properties
public import CatLib.FusionCategory.Unitarity.CStar.Polar

@[expose] public section
open CatLib
/-! # C*-categories: diagonal form and square roots of self-adjoint endomorphisms -/

universe v u

open CategoryTheory
open scoped ComplexOrder

namespace CatLib.TensorCategory

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [AdmitsLocallyFinite ℂ D]
  [HasSimpleBiproducts D] [DaggerCategory D] [DaggerLinear D] [PositiveDagger D]

omit [HasSimpleBiproducts D] in
/-- The morphisms from a simple object `S` to `Y` have an orthonormal basis of eigenvectors of a
self-adjoint endomorphism `k` of `Y`, with real eigenvalues. -/
theorem exists_orthonormal_eigen_hom (S : D) [Simple S] {Y : D} (k : Y ⟶ Y)
    (hk : dagger k = k) :
    ∃ (v : Fin (Module.finrank ℂ (S ⟶ Y)) → (S ⟶ Y)) (μ : Fin (Module.finrank ℂ (S ⟶ Y)) → ℝ),
      (∀ a b, v a ≫ dagger (v b) = if a = b then 𝟙 S else 0) ∧
      (∀ u : S ⟶ Y, ∑ a, (u ≫ dagger (v a)) ≫ v a = u) ∧
      ∀ a, v a ≫ k = (μ a : ℂ) • v a := by
  let core : InnerProductSpace.Core ℂ (S ⟶ Y) := homInnerCore S Y
  let _ : NormedAddCommGroup (S ⟶ Y) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ Y) _ _ _ core
  let _ : InnerProductSpace ℂ (S ⟶ Y) := InnerProductSpace.ofCore _
  have : Module.Finite ℂ (S ⟶ Y) := AdmitsLocallyFinite.finite_hom (k := ℂ) S Y
  have hinner : ∀ u w : S ⟶ Y, inner ℂ u w = daggerInner w u := fun _ _ => rfl
  have hT : (Linear.rightComp ℂ S k).IsSymmetric := by
    intro x y
    rw [hinner, hinner, Linear.rightComp_apply, Linear.rightComp_apply, daggerInner_comp_left,
      hk]
  let b : OrthonormalBasis (Fin (Module.finrank ℂ (S ⟶ Y))) ℂ (S ⟶ Y) :=
    hT.eigenvectorBasis rfl
  refine ⟨fun a => b a, hT.eigenvalues rfl, fun a a' => ?_, fun u => ?_, fun a => ?_⟩
  · rw [comp_dagger_eq_daggerInner_smul, ← hinner, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : a = a'
    · rw [ite_eq_left h.symm, ite_eq_left h, one_smul]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_smul]
  · have h := b.sum_repr' u
    simp only [hinner] at h
    simp only [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]
    exact h
  · exact hT.apply_eigenvectorBasis rfl a

/-- The diagonal form of a self-adjoint endomorphism `k` of `Y`: an isometric decomposition of
`Y` whose summands are eigenvectors of `k`, with real eigenvalues. -/
theorem exists_isometricDecomposition_eigen {Y : D} (k : Y ⟶ Y) (hk : dagger k = k) :
    ∃ (d : IsometricDecomposition Y) (μ : d.J → ℝ), ∀ a, d.v a ≫ k = (μ a : ℂ) • d.v a := by
  choose w ν hw₁ hw₂ hw₃ using fun i : SimpleClass D => exists_orthonormal_eigen_hom i.rep k hk
  obtain ⟨d, hd⟩ := exists_isometricDecomposition_of_orthonormal Y w hw₁ hw₂
  choose β hβ using hd
  exact ⟨d, fun a => ν (d.cls a) (β a), fun a => by rw [hβ a, hw₃]⟩

/-- A self-adjoint endomorphism `k` that is positive on the morphisms out of simple objects has a
self-adjoint square root `g`; when `k` is an isomorphism, so is `g`. -/
theorem exists_dagger_eq_self_and_comp_self_eq {d : D} (k : d ⟶ d) (hk : dagger k = k)
    (hpos : ∀ (S : D) [Simple S] (w : S ⟶ d),
      ∃ r : ℝ, 0 ≤ r ∧ w ≫ k ≫ dagger w = (r : ℂ) • 𝟙 S) :
    ∃ g : d ⟶ d, dagger g = g ∧ g ≫ g = k ∧ (IsIso k → IsIso g) := by
  obtain ⟨dd, μ, hμ⟩ := exists_isometricDecomposition_eigen k hk
  -- the eigenvalues are non-negative
  have hμ0 : ∀ a, 0 ≤ μ a := by
    intro a
    obtain ⟨r, hr, hr'⟩ := hpos (dd.cls a).rep (dd.v a)
    rw [← Category.assoc, hμ a, Linear.smul_comp, dd.comp_dagger_self] at hr'
    have h := smul_left_injective ℂ (id_nonzero (dd.cls a).rep) hr'
    rw [Complex.ofReal_inj] at h
    rw [h]
    exact hr
  have hk' := dd.eq_sum_smul_of_eigen hμ
  have hsq : ∀ a, ((Real.sqrt (μ a) : ℝ) : ℂ) * ((Real.sqrt (μ a) : ℝ) : ℂ) = (μ a : ℂ) :=
    fun a => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 a)]
  refine ⟨∑ a, ((Real.sqrt (μ a) : ℝ) : ℂ) • (dagger (dd.v a) ≫ dd.v a), ?_, ?_, fun hiso => ?_⟩
  · rw [dd.dagger_sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [Complex.conj_ofReal]
  · rw [dd.sum_smul_comp_sum_smul, hk']
    exact Finset.sum_congr rfl fun a _ => by rw [hsq a]
  · -- the eigenvalues of an isomorphism are non-zero
    have hμne : ∀ a, ((Real.sqrt (μ a) : ℝ) : ℂ) ≠ 0 := by
      intro a h0
      have h1 : (μ a : ℂ) = 0 := by rw [← hsq a, h0, mul_zero]
      have h2 : dd.v a ≫ k = 0 := by rw [hμ a, h1, zero_smul]
      have h3 : dd.v a = 0 := by
        rw [← Category.comp_id (dd.v a), ← IsIso.hom_inv_id k, ← Category.assoc, h2,
          Limits.zero_comp]
      have h4 := dd.comp_dagger_self a
      rw [h3, Limits.zero_comp] at h4
      exact id_nonzero (dd.cls a).rep h4.symm
    have hone : ∑ a, (1 : ℂ) • (dagger (dd.v a) ≫ dd.v a) = 𝟙 d := by
      simp only [one_smul]
      exact dd.sum_dagger_comp
    refine ⟨⟨∑ a, ((Real.sqrt (μ a) : ℝ) : ℂ)⁻¹ • (dagger (dd.v a) ≫ dd.v a), ?_, ?_⟩⟩
    · rw [dd.sum_smul_comp_sum_smul, ← hone]
      exact Finset.sum_congr rfl fun a _ => by rw [mul_inv_cancel₀ (hμne a)]
    · rw [dd.sum_smul_comp_sum_smul, ← hone]
      exact Finset.sum_congr rfl fun a _ => by rw [inv_mul_cancel₀ (hμne a)]

/-- A self-adjoint isomorphism `k` that is positive on the morphisms out of simple objects is of
the form `g ≫ g†` with `g` an isomorphism. -/
theorem exists_isIso_eq_comp_dagger_of_forall_simple {d : D} (k : d ⟶ d) [IsIso k]
    (hk : dagger k = k)
    (hpos : ∀ (S : D) [Simple S] (w : S ⟶ d),
      ∃ r : ℝ, 0 ≤ r ∧ w ≫ k ≫ dagger w = (r : ℂ) • 𝟙 S) :
    ∃ g : d ⟶ d, IsIso g ∧ k = g ≫ dagger g := by
  obtain ⟨g, hg, hgg, hiso⟩ := exists_dagger_eq_self_and_comp_self_eq k hk hpos
  exact ⟨g, hiso inferInstance, by rw [hg, hgg]⟩

end CatLib.TensorCategory
