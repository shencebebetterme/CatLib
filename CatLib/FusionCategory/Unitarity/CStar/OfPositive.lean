/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A semisimple category with positive forms on the morphisms out of simple objects is a C*-category.
-/
public import CatLib.FusionCategory.Unitarity.CStar.Polar
public import CatLib.FusionCategory.Unitarity.Linear.NormSq

@[expose] public section
open CatLib
/-! # C*-positivity from positive forms -/

universe v u

open CategoryTheory
open scoped ComplexOrder

namespace CatLib.TensorCategory

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [AdmitsLocallyFinite ℂ D]
  [DaggerCategory D] [DaggerLinear D]

/-- For a morphism `u` out of a simple object, `u ≫ u†` is a real multiple of the identity. -/
theorem comp_dagger_self_eq_re_smul {S Y : D} [Simple S] (u : S ⟶ Y) :
    u ≫ dagger u = ((daggerInner u u).re : ℂ) • 𝟙 S := by
  rw [Complex.conj_eq_iff_re.1 (conj_daggerInner u u)]
  exact comp_dagger_eq_daggerInner_smul u u

/-- For a morphism `u` out of a simple object, the scalar of `u ≫ u†` is the only real number
`r` with `u ≫ u† = r • 𝟙`. -/
theorem daggerInner_re_eq_of_comp_dagger_self {S Y : D} [Simple S] {u : S ⟶ Y} {r : ℝ}
    (h : u ≫ dagger u = (r : ℂ) • 𝟙 S) : (daggerInner u u).re = r := by
  rw [comp_dagger_self_eq_re_smul] at h
  exact Complex.ofReal_injective (smul_left_injective ℂ (id_nonzero S) h)

variable (hproper : ∀ {X Y : D} (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)

include hproper in
/-- For a proper dagger the scalar of `u ≫ u†` vanishes only at `0`. -/
theorem daggerInner_re_ne_zero {S Y : D} [Simple S] {u : S ⟶ Y} (hu : u ≠ 0) :
    (daggerInner u u).re ≠ 0 := fun h => hu <| by
  refine (dagger_eq_zero_iff u).1 (hproper (dagger u) ?_)
  rw [dagger_dagger, comp_dagger_self_eq_re_smul, h, Complex.ofReal_zero, zero_smul]

include hproper in
/-- **A proper dagger with positive forms on the morphisms out of simple objects is
C*-positive.** -/
theorem isCStarPositive_of_forall_simple_nonneg [HasSimpleBiproducts D]
    (hpos : ∀ (S : D) [Simple S] {Y : D} (u : S ⟶ Y), 0 ≤ (daggerInner u u).re) :
    IsCStarPositive D := by
  intro X Y f
  have hk : dagger (f ≫ dagger f) = f ≫ dagger f := by rw [dagger_comp, dagger_dagger]
  have key : ∀ i : SimpleClass D, ∃ (v : Fin (Module.finrank ℂ (i.rep ⟶ X)) → (i.rep ⟶ X))
      (μ : Fin (Module.finrank ℂ (i.rep ⟶ X)) → ℝ),
      (∀ a b, v a ≫ dagger (v b) = if a = b then 𝟙 i.rep else 0) ∧
      (∀ u : i.rep ⟶ X, ∑ a, (u ≫ dagger (v a)) ≫ v a = u) ∧
      ∀ a, v a ≫ f ≫ dagger f = (μ a : ℂ) • v a := by
    intro i
    let core : InnerProductSpace.Core ℂ (i.rep ⟶ X) :=
      { inner := fun u v => daggerInner v u
        conj_inner_symm := fun u v => conj_daggerInner u v
        re_inner_nonneg := fun u => hpos i.rep u
        add_left := fun u v w => daggerInner_add_right w u v
        smul_left := fun u v c => daggerInner_smul_right c v u
        definite := fun u hu => by
          change daggerInner u u = 0 at hu
          by_contra hu0
          exact daggerInner_re_ne_zero hproper hu0 (by rw [hu, Complex.zero_re]) }
    let _ : NormedAddCommGroup (i.rep ⟶ X) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℂ (i.rep ⟶ X) _ _ _ core
    let _ : InnerProductSpace ℂ (i.rep ⟶ X) := InnerProductSpace.ofCore _
    have : Module.Finite ℂ (i.rep ⟶ X) := AdmitsLocallyFinite.finite_hom (k := ℂ) i.rep X
    have hinner : ∀ u w : i.rep ⟶ X, inner ℂ u w = daggerInner w u := fun _ _ => rfl
    have hT : (Linear.rightComp ℂ i.rep (f ≫ dagger f)).IsSymmetric := by
      intro x y
      rw [hinner, hinner, Linear.rightComp_apply, Linear.rightComp_apply, daggerInner_comp_left,
        hk]
    let b : OrthonormalBasis (Fin (Module.finrank ℂ (i.rep ⟶ X))) ℂ (i.rep ⟶ X) :=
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
  choose w ν hw₁ hw₂ hw₃ using key
  obtain ⟨d, hd⟩ := exists_isometricDecomposition_of_orthonormal X w hw₁ hw₂
  choose β hβ using hd
  have hμ : ∀ a, d.v a ≫ f ≫ dagger f = (ν (d.cls a) (β a) : ℂ) • d.v a := fun a => by
    rw [hβ a, hw₃]
  have hμ0 : ∀ a, 0 ≤ ν (d.cls a) (β a) := fun a => by
    refine (hpos (d.cls a).rep (d.v a ≫ f)).trans_eq (daggerInner_re_eq_of_comp_dagger_self ?_)
    rw [dagger_comp, Category.assoc, reassoc_of% hμ a, Linear.smul_comp, d.comp_dagger_self]
  have hsq : ∀ a, ((Real.sqrt (ν (d.cls a) (β a)) : ℝ) : ℂ) *
      ((Real.sqrt (ν (d.cls a) (β a)) : ℝ) : ℂ) = (ν (d.cls a) (β a) : ℂ) :=
    fun a => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 a)]
  refine ⟨∑ a, ((Real.sqrt (ν (d.cls a) (β a)) : ℝ) : ℂ) • (dagger (d.v a) ≫ d.v a), ?_⟩
  rw [d.dagger_sum_smul, d.eq_sum_smul_of_eigen hμ]
  simp only [Complex.conj_ofReal]
  rw [d.sum_smul_comp_sum_smul]
  exact Finset.sum_congr rfl fun a _ => by rw [hsq a]

end CatLib.TensorCategory
