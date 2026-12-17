/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:49:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SubquotientImage

/-! # Simple constituents of a subquotient generator (EGNO 1.8.17–19)

Every simple subquotient of a direct sum occurs in an individual summand.
Thus a subquotient generator yields finitely many simple classes. The remaining
part of Gabber's theorem is the existence of enough projectives.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C]

include k

/-- A simple subquotient of a finite direct sum occurs in some summand.
Restrict to a nonzero coordinate. Either its kernel still surjects onto
the simple, decreasing length, or the quotient descends to the coordinate image. -/
theorem IsSubquotientOf.simple_biproduct {ι : Type*} [Fintype ι] {V : ι → C}
    {S : C} [Simple S] (h : IsSubquotientOf S (⨁ V)) :
    ∃ j, IsSubquotientOf S (V j) := by
  obtain ⟨A, i, p, mi, ep⟩ := h
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) A
  generalize hn : s.length = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    obtain ⟨j, nj⟩ : ∃ j, i ≫ biproduct.π V j ≠ 0 := by
      by_contra! zero
      have z : i = 0 := by
        apply biproduct.hom_ext
        intro l
        rw [zero l, zero_comp]
      exact Simple.not_isZero S (IsZero.of_epi p (IsZero.of_mono_eq_zero i z))
    let f := i ≫ biproduct.π V j
    let q := factorThruImage f
    by_cases z : kernel.ι q ≫ p = 0
    · exact ⟨j, image f, image.ι f, Abelian.epiDesc q p z, inferInstance,
        epi_of_epi_fac (Abelian.comp_epiDesc q p z)⟩
    · have proper : ¬ IsIso (kernel.ι q) := by
        intro iso
        have eq : q = 0 := (cancel_epi (kernel.ι q)).mp (by simp)
        exact nj (show f = 0 from by rw [← image.fac f, show factorThruImage f = 0 from eq, zero_comp])
      obtain ⟨t, ht⟩ := s.exists_shorter_of_mono (kernel.ι q) proper
      exact ih _ (ht.trans_eq hn) (kernel q) (kernel.ι q ≫ i) (kernel.ι q ≫ p)
        (by infer_instance) (epi_of_nonzero_to_simple z) t rfl

/-- A simple subquotient occurs in every composition series. -/
theorem ObjectCompositionSeries.mem_factors_of_subquotient {S X : C} [Simple S]
    (s : ObjectCompositionSeries X) (h : IsSubquotientOf S X) : SimpleClass.of S ∈ s.factors := by
  obtain ⟨A, i, p, mi, ep⟩ := h
  have ex : (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
    { exact := ShortComplex.exact_cokernel i }
  let t := (LocallyFinite.finite_length (k := k) A).some
  have nz : p ≠ 0 := fun eq => Simple.not_isZero _ (IsZero.of_epi_eq_zero p eq)
  rw [ObjectCompositionSeries.factors_add ex t s
    (LocallyFinite.finite_length (k := k) (cokernel i)).some]
  exact Multiset.mem_add.mpr (Or.inl (t.mem_factors_of_nonzero nz))

/-- In a locally finite abelian category every simple occurs among the
finitely many constituents of any subquotient generator. -/
theorem IsSubquotientGenerator.finite_simples {G : C} (h : IsSubquotientGenerator G) :
    Finite (SimpleClass C) := by
  let s := (LocallyFinite.finite_length (k := k) G).some
  apply Finite.of_surjective (fun i : ↥s.factors.toFinset => i.val)
  intro i
  obtain ⟨n, sub⟩ := h i.rep
  obtain ⟨j, hj⟩ := sub.simple_biproduct k
  have mem := s.mem_factors_of_subquotient k hj
  exact ⟨⟨i, by simpa using mem⟩, rfl⟩

/-- With a subquotient generator, enough projectives already imply the
existence of a projective separator and hence of all projective covers. -/
theorem IsSubquotientGenerator.finiteAbelian_iff_enoughProjectives {G : C}
    (h : IsSubquotientGenerator G) : FiniteAbelianCategory k C ↔ EnoughProjectives C := by
  constructor
  · intro _
    infer_instance
  · intro _
    have := h.finite_simples k
    obtain ⟨P, proj, sep⟩ := LocallyFinite.exists_projective_separator (C := C) k
    exact FiniteAbelianCategory.ofProjectiveSeparator k P sep

end CatLib

namespace CatLib.subquotientImage
open CategoryTheory Limits

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [FiniteAbelianCategory k C] [LocallyFinite k D] (F : C ⥤ D)
    [F.Additive] [F.PreservesEpimorphisms]

include k

/-- The image in EGNO 1.8.19 has finitely many simple classes, independently
of the projective existence statement in Gabber's theorem. -/
theorem finite_simples : Finite (SimpleClass (subquotientImage F).FullSubcategory) := by
  obtain ⟨G, _, _, gen⟩ := exists_subquotientGenerator k F
  exact gen.finite_simples k

/-- The remaining input of EGNO 1.8.17 needed for 1.8.19 is enough projectives
in the image. No projectivity of the images of source projectives is assumed. -/
theorem finiteAbelian_iff_enoughProjectives :
    FiniteAbelianCategory k (subquotientImage F).FullSubcategory ↔
      EnoughProjectives (subquotientImage F).FullSubcategory := by
  obtain ⟨G, _, _, gen⟩ := exists_subquotientGenerator k F
  exact gen.finiteAbelian_iff_enoughProjectives k

end CatLib.subquotientImage
