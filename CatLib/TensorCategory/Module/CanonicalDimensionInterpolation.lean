/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:03:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalDimensionPencil
public import CatLib.TensorCategory.Module.CanonicalDimensionCopairing
public import CatLib.TensorCategory.Module.BimodulePresentation

/-! # Normalizing a separable Frobenius algebra

A separability section and a Frobenius coproduct span a pencil of bimodule
maps. Over an infinite ground field, some member has both a nondegenerate
copairing and invertible multiplication after comultiplication. This
criterion also applies when the tensor unit decomposes.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

section Pairing
variable {E : Type*} [Category* E] [MonoidalCategory E] {A : E} [MonObj A] [ComonObj A]

/-- The unit followed by the coproduct and the product followed by the
counit give the two triangles of a perfect pairing. -/
@[instance_reducible] def frobeniusPairing (h : IsFrobeniusAlgebraObject A) : ExactPairing A A where
  coevaluation' := η[A] ≫ ComonObj.comul (X := A)
  evaluation' := μ[A] ≫ ComonObj.counit (X := A)
  coevaluation_evaluation' := by
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← reassoc_of% h.1, MonObj.mul_one_assoc, ComonObj.counit_comul]
  evaluation_coevaluation' := by
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← reassoc_of% h.2, MonObj.one_mul_assoc, ComonObj.comul_counit]

end Pairing

section Normalize
variable (k : Type*) [Field k] [Infinite k] {E : Type*} [Category* E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  (A : E) [MonObj A] [FiniteDimensional k (A ⟶ A)]

include k in
/-- A separable algebra admitting a Frobenius structure admits one for
which multiplication after the coproduct is invertible. -/
theorem exists_normalized_frobenius (sep : IsSeparableAlgebraObject A) (c : ComonObj A)
    (frob : @IsFrobeniusAlgebraObject E _ _ A _ c) :
    ∃ d : ComonObj A, @IsFrobeniusAlgebraObject E _ _ A _ d ∧ IsIso (d.comul ≫ μ[A]) := by
  let := c
  let p := frobeniusPairing frob
  let := p
  obtain ⟨s, hs, split⟩ := sep
  let e := tensorLeftHomEquiv (𝟙_ E) A A A
  let a : A ⟶ A := (ρ_ A).inv ≫ e.symm (η[A] ≫ s)
  have ha : p.coevaluation' ≫ A ◁ a = η[A] ≫ s := by
    apply e.symm.injective
    change (tensorLeftHomEquiv _ _ _ _).symm (η_ A A ≫ A ◁ a) = _
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
    simp [a]
  obtain ⟨t,ha',hb⟩ := exists_isIso_pencil k a (c.comul ≫ μ[A])
  let q := exactPairingCongrRight (asIso (a + t • 𝟙 A)).symm (X := A)
  let v := s + t • c.comul
  have hv : IsBimoduleComultiplication v := by
    constructor
    · simpa only [v, Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add,
        Linear.comp_smul, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Preadditive.add_comp]
        using congrArg₂ (· + ·) hs.1 (congrArg (t • ·) frob.1)
    · simpa only [v, Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight,
        Linear.comp_smul, Linear.smul_comp, MonoidalLinear.smul_whiskerRight, Preadditive.add_comp]
        using congrArg₂ (· + ·) hs.2 (congrArg (t • ·) frob.2)
  have cup : η[A] ≫ v = q.coevaluation' := by
    change η[A] ≫ (s + t • c.comul) = p.coevaluation' ≫ A ◁ (a + t • 𝟙 A)
    rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Preadditive.comp_add, Preadditive.comp_add, Linear.comp_smul,
      Linear.comp_smul, Category.comp_id, ha]
    rfl
  obtain ⟨d,hd,hdv⟩ := exists_frobenius_of_copairing hv q cup
  refine ⟨d, hd, ?_⟩
  rwa [hdv, show v ≫ μ[A] = 𝟙 A + t • (c.comul ≫ μ[A]) by
    rw [show v = s + t • c.comul from rfl, Preadditive.add_comp, Linear.smul_comp, split]]

end Normalize

section Separability
variable {E : Type*} [Category* E] [MonoidalCategory E] (A : Mon E)
  [ComonObj A.X] (frob : IsFrobeniusAlgebraObject A.X)

include frob in
/-- An invertible Frobenius handle gives a splitting of multiplication in
the bimodule category, by precomposing the coproduct with its inverse. -/
theorem separable_of_comul_mul_isIso [IsIso (ComonObj.comul (X := A.X) ≫ μ[A.X])] :
    IsSeparableAlgebraObject A.X := by
  let d := Bimodule.comultiplicationHom A (ComonObj.comul (X := A.X)) frob
  let t := d ≫ Bimodule.multiplicationCover A
  let : IsIso t.f.f := inferInstanceAs (IsIso (ComonObj.comul (X := A.X) ≫ μ[A.X]))
  let : IsIso t.f := Monad.algebra_iso_of_iso _ t.f
  let : IsIso t := Monad.algebra_iso_of_iso _ t
  apply (Bimodule.separable_iff_split_multiplicationCover A).2
  exact IsSplitEpi.mk' ⟨inv t ≫ d, by rw [Category.assoc]; exact IsIso.inv_hom_id t⟩

end Separability
end CatLib.CanonicalAlgebra
