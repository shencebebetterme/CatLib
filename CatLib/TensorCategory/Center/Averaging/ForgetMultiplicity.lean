/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The matrix of the forgetful functor from the Drinfeld centre on classes of simple objects.
-/
public import CatLib.CategoryTheory.MonoidalDual
public import CatLib.TensorCategory.Center.Regular
public import CatLib.CategoryTheory.Semisimple.SchurMultiplicity
public import CatLib.CategoryTheory.Semisimple.TensorClass

@[expose] public section
open CatLib
/-! # The matrix of the forgetful functor from the Drinfeld centre -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Semisimple

universe v u w w'

namespace CenterInduction

open CatLib.TensorCategory

section Family

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]
variable {k : Type*} [Field k] [Linear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C}

/-- Multiplicities in a tensor product whose left factor is decomposed over a finite split
semisimple family `X`: the multiplicity of `X j` in `P ⊗ Q` is the sum over `u` of the
multiplicity of `X u` in `P` times the multiplicity of `X j` in `X u ⊗ Q`. -/
theorem finrank_hom_tensor_decomp_left (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (P Q : C) (j : ι) :
    Module.finrank k (X j ⟶ P ⊗ Q) =
      ∑ u, Module.finrank k (X u ⟶ P) * Module.finrank k (X j ⟶ X u ⊗ Q) := by
  have hfin : ∀ u, Module.Finite k (X j ⟶ (tensorRight Q).obj (X u)) := fun u =>
    (h.decomp _).some.finite_hom h.orth h.scalar h0 j
  exact (h.decomp P).some.finrank_hom_map (tensorRight Q) h.orth h.scalar h0 (X j)

variable [MonoidalLinear k C]

variable {A : Type*} [Fintype A] {Y : A → DrinfeldCenter C}

omit [Fintype ι] in
/-- **Multiplicities under the forgetful functor.** The multiplicity of `X j` in the underlying
object of an object `Z` of the Drinfeld centre is the sum over the family `Y` of the centre of
the multiplicity of `Y a` in `Z` times the multiplicity of `X j` in the underlying object of
`Y a`. -/
theorem finrank_hom_forget (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hY : IsSplitSemisimple k Y) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (Z : DrinfeldCenter C) (j : ι) :
    Module.finrank k (X j ⟶ (DrinfeldCenter.forget C).obj Z) =
      ∑ a, Module.finrank k (Y a ⟶ Z) *
        Module.finrank k (X j ⟶ (DrinfeldCenter.forget C).obj (Y a)) := by
  have hfin : ∀ a, Module.Finite k (X j ⟶ (DrinfeldCenter.forget C).obj (Y a)) := fun a =>
    (h.decomp _).some.finite_hom h.orth h.scalar h0 j
  exact (hY.decomp Z).some.finrank_hom_map (DrinfeldCenter.forget C) hY.orth hY.scalar hY0 (X j)

variable (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)] [RigidCategory C]
  [∀ i, HasBiproduct (summand X X' (X i))]

/-- **The induction identity.** For finite split semisimple families `X` of `C` and `Y` of the
Drinfeld centre: the sum over `a` of the products of the multiplicities of `X i` and of `X j` in
the underlying object of `Y a` is the multiplicity of `X j` in `⨁ₜ X' t ⊗ X i ⊗ X t`, the
underlying object of the induction of `X i`. -/
theorem sum_finrank_hom_forget_mul_eq_finrank_indObj (h : IsSplitSemisimple k X)
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (hY : IsSplitSemisimple k Y) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (i j : ι) :
    ∑ a, Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y a)) *
        Module.finrank k (X j ⟶ (DrinfeldCenter.forget C).obj (Y a)) =
      ∑ t, Module.finrank k (X j ⟶ X' t ⊗ X i ⊗ X t) := by
  let I : DrinfeldCenter C := induction X' (X i) h
  have h1 := finrank_hom_forget h h0 hY hY0 I j
  have h2 : ∀ a, Module.finrank k (Y a ⟶ I) =
      Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y a)) := fun a => by
    rw [← (hY.decomp I).some.finrank_hom_comm hY.orth hY.scalar hY0 a]
    exact finrank_induction_hom X' h (Y a)
  rw [Finset.sum_congr rfl fun a _ => by rw [h2 a]] at h1
  rw [← h1]
  have hfin : ∀ t, Module.Finite k (X j ⟶ summand X X' (X i) t) := fun t =>
    (h.decomp _).some.finite_hom h.orth h.scalar h0 j
  change Module.finrank k (X j ⟶ ⨁ summand X X' (X i)) = _
  exact finrank_hom_biproduct_eq_sum (k := k) (summand X X' (X i)) (X j)

/-- The induction identity with the multiplicity of `X j` in `(X' t ⊗ X i) ⊗ X t` expanded
through the summands `X u` of `X' t ⊗ X i`. -/
theorem sum_finrank_hom_forget_mul' (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hY : IsSplitSemisimple k Y) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (i j : ι) :
    ∑ a, Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y a)) *
        Module.finrank k (X j ⟶ (DrinfeldCenter.forget C).obj (Y a)) =
      ∑ t, ∑ u, Module.finrank k (X u ⟶ X' t ⊗ X i) * Module.finrank k (X j ⟶ X u ⊗ X t) := by
  rw [sum_finrank_hom_forget_mul_eq_finrank_indObj X' h h0 hY hY0 i j]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← (Linear.homCongr k (Iso.refl (X j)) (α_ (X' t) (X i) (X t))).finrank_eq]
  exact finrank_hom_tensor_decomp_left h h0 (X' t ⊗ X i) (X t) j

end Family

section SimpleClass

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The multiplicity of the chosen representative of a class `x` of simple objects of `C` in the
underlying object of the chosen representative of a class `z` of simple objects of the Drinfeld
centre of `C`: the matrix of the forgetful functor on the classes of simple objects. -/
noncomputable def forgetMult (z : SimpleClass (DrinfeldCenter C)) (x : SimpleClass C) : ℕ :=
  Module.finrank k (x.rep ⟶ (DrinfeldCenter.forget C).obj z.rep)

variable [AdmitsFusion k C] [AdmitsFusion k (DrinfeldCenter C)]

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (DrinfeldCenter C))]

/-- **The induction identity for the matrix of the forgetful functor.** For classes `x`, `y` of
simple objects of `C`: the sum over the classes `z` of simple objects of the Drinfeld centre of
the products of the multiplicities of `x` and of `y` in the underlying object of `z` is the
multiplicity of `y` in `⨁ₜ (t* ⊗ x) ⊗ t`, written with fusion multiplicities as the sum over the
classes `t`, `u` of `N_{t*,x}^u N_{u,t}^y`. -/
theorem sum_forgetMult_mul_forgetMult' (x y : SimpleClass C) :
    ∑ z, forgetMult k z x * forgetMult k z y =
      ∑ t : SimpleClass C, ∑ u : SimpleClass C,
        fusionMultiplicity k (SimpleClass.dual k t).rep x.rep u.rep *
          fusionMultiplicity k u.rep t.rep y.rep := by
  have hC : AdmitsFusion k C := inferInstance
  have hZ : AdmitsFusion k (DrinfeldCenter C) := inferInstance
  obtain ⟨R⟩ := AdmitsMultitensor.hasDuals (k := k) (C := C)
  let X' : SimpleClass C → C := fun t => (SimpleClass.dual k t).rep
  let _ : ∀ t : SimpleClass C, ExactPairing t.rep (X' t) := fun t =>
    (SimpleClass.exactPairing_dual k t).some
  have h := isSplitSemisimple_out k hC
  have hY := isSplitSemisimple_out k hZ
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact sum_finrank_hom_forget_mul' X' h (fun i => SimpleClass.id_out_ne_zero i) hY
    (fun a => SimpleClass.id_out_ne_zero a) x y

end SimpleClass

end CenterInduction
