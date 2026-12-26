/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.DeligneProduct.LinearLift
public import CatLib.TensorCategory.DeligneProductBox
public import CatLib.TensorCategory.ModularDeligneProduct
public import CatLib.FusionCategory.Witt.CenterCancellation
public import CatLib.FusionCategory.Witt.LagrangianCenter
public import CatLib.FusionCategory.Witt.Products
public import CatLib.TensorCategory.WittRelation.ProductExtension
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.RingTheory.Finiteness.Small

@[expose] public section
open CatLib
/-! # Condensing a connected étale algebra in a Witt class -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple MonObj

universe w v u

namespace CatLib.TensorCategory

/-- An algebra of a fusion category with a line of morphisms from the unit object and of
Frobenius–Perron dimension less than `2` is isomorphic to the unit algebra. -/
theorem exists_isMonHom_iso_unit_of_FPdim_lt_two (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [AdmitsFusion k C] {A : C} [MonObj A]
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) (h2 : FPdim A < 2) :
    ∃ e : A ≅ 𝟙_ C, IsMonHom e.hom := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hker := AdmitsLocallyFinite.hasKernels k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨i⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  -- every summand is a copy of the unit object
  have hone : ∀ a : SimpleClass C, a ≠ SimpleClass.unit C k →
      Module.finrank k (a.rep ⟶ A) = 0 := by
    intro a ha
    by_contra h0
    have hsum : ∑ x ∈ ({SimpleClass.unit C k, a} : Finset (SimpleClass C)),
        (Module.finrank k (x.rep ⟶ A) : ℝ) * FPdim x.rep ≤ FPdim A := by
      rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k A]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (FrobeniusPerron.one_le_FPdim k x.rep (Simple.not_isZero _)))
    rw [Finset.sum_pair (Ne.symm ha), (Linear.homCongr k i (Iso.refl A)).finrank_eq, hA,
      FrobeniusPerron.FPdim_unit_out] at hsum
    have h1 : (1 : ℝ) ≤ (Module.finrank k (a.rep ⟶ A) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have h3 := one_le_mul_of_one_le_of_one_le h1
      (FrobeniusPerron.one_le_FPdim k a.rep (Simple.not_isZero _))
    push_cast at hsum
    linarith
  -- so the retraction of the unit of the algebra is inverse to it
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := simple_unit_of_isSemisimple k (C := C)
  obtain ⟨e, he⟩ := HasSimpleBiproduct.exists_comp_eq_id (CatLib.HasSimpleBiproducts.decompose A)
    (one_ne_zero_of_finrank_eq_one k hA)
  obtain ⟨E⟩ := nonempty_decomposition_out k A
  have hd : e ≫ η[A] = 𝟙 A := by
    have hj : ∀ j, E.ι j ≫ e ≫ η[A] = E.ι j := fun j => by
      by_cases ha : E.idx j = SimpleClass.unit C k
      · obtain ⟨u⟩ : Nonempty ((E.idx j).rep ≅ 𝟙_ C) := ⟨eqToIso (congrArg _ ha) ≪≫ i⟩
        obtain ⟨c, hc⟩ := exists_eq_smul_one_of_finrank_eq_one k hA (u.inv ≫ E.ι j)
        rw [← cancel_epi u.inv, ← Category.assoc, hc, Linear.smul_comp, reassoc_of% he]
      · have : Subsingleton ((E.idx j).rep ⟶ A) :=
          Module.finrank_zero_iff.1 (hone _ ha)
        exact Subsingleton.elim _ _
    rw [← Category.id_comp (e ≫ η[A]), ← E.total, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, hj j]
  refine ⟨⟨e, η[A], hd, he⟩, ⟨he, ?_⟩⟩
  have : IsIso η[A] := ⟨⟨e, he, hd⟩⟩
  rw [← cancel_epi (η[A] ⊗ₘ η[A]), tensorHom_comp_tensorHom_assoc, he, id_tensorHom_id,
    Category.id_comp]
  have h : (η[A] ⊗ₘ η[A]) ≫ μ[A] = (λ_ (𝟙_ C)).hom ≫ η[A] := by
    rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]
  rw [← Category.assoc, h, Category.assoc, he, Category.comp_id]
  rfl

end CatLib.TensorCategory
