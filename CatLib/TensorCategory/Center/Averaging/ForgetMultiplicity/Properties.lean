/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Center.ForgetMultiplicity.
-/
module
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
/-
The matrix of the forgetful functor from the Drinfeld centre on classes of simple objects.
-/
public import CatLib.TensorCategory.Center.Averaging.ForgetMultiplicity
public import CatLib.TensorCategory.Center.Averaging.InductionDimension.Properties
public import CatLib.CategoryTheory.Semisimple.SchurMultiplicity.Properties
public import CatLib.CategoryTheory.Semisimple.TensorClass.Properties
public import CatLib.TensorCategory.SimpleClassInvolution.Properties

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

/-- Multiplicities in a tensor product whose right factor is decomposed over a finite split
semisimple family `X`: the multiplicity of `X j` in `P ⊗ Q` is the sum over `u` of the
multiplicity of `X u` in `Q` times the multiplicity of `X j` in `P ⊗ X u`. -/
theorem finrank_hom_tensor_decomp_right (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (P Q : C) (j : ι) :
    Module.finrank k (X j ⟶ P ⊗ Q) =
      ∑ u, Module.finrank k (X u ⟶ Q) * Module.finrank k (X j ⟶ P ⊗ X u) := by
  have hfin : ∀ u, Module.Finite k (X j ⟶ (tensorLeft P).obj (X u)) := fun u =>
    (h.decomp _).some.finite_hom h.orth h.scalar h0 j
  exact (h.decomp Q).some.finrank_hom_map (tensorLeft P) h.orth h.scalar h0 (X j)

variable [MonoidalLinear k C]

omit [Fintype ι] in
/-- Morphisms between duals: for exact pairings `(x, x')` and `(W, W')`, the spaces of morphisms
`x' ⟶ W'` and `W ⟶ x` have the same dimension. -/
theorem finrank_hom_dual (x x' W W' : C) [ExactPairing x x'] [ExactPairing W W'] :
    Module.finrank k (x' ⟶ W') = Module.finrank k (W ⟶ x) := by
  have e1 : Module.finrank k (x' ⊗ W ⟶ 𝟙_ C) = Module.finrank k (x' ⟶ W') :=
    (CategoryTheory.Semisimple.tensorRightHomLinearEquiv (k := k) x' W W' (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl x') (λ_ W')).finrank_eq
  have e2 : Module.finrank k (x' ⊗ W ⟶ 𝟙_ C) = Module.finrank k (W ⟶ x) :=
    (CategoryTheory.Semisimple.tensorLeftHomLinearEquiv (k := k) W x x' (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl W) (ρ_ x)).finrank_eq
  rw [← e1, e2]

variable {A : Type*} [Fintype A] {Y : A → DrinfeldCenter C}

/-- **The forgetful functor and tensor products.** For members `Y a`, `Y b` of a finite split
semisimple family of the Drinfeld centre and a member `X i` of a finite split semisimple family
of `C`: the sum over `c` of the multiplicity of `Y c` in `Y a ⊗ Y b` times the multiplicity of
`X i` in the underlying object of `Y c` is the sum over `i₁`, `i₂` of the multiplicities of
`X i₁` and `X i₂` in the underlying objects of `Y a` and `Y b` times the multiplicity of `X i` in
`X i₁ ⊗ X i₂`. -/
theorem sum_finrank_hom_tensor_mul_forget (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (hY : IsSplitSemisimple k Y) (hY0 : ∀ a, 𝟙 (Y a) ≠ 0) (a b : A) (i : ι) :
    ∑ c, Module.finrank k (Y c ⟶ Y a ⊗ Y b) *
        Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y c)) =
      ∑ i₁, ∑ i₂, Module.finrank k (X i₁ ⟶ (DrinfeldCenter.forget C).obj (Y a)) *
        Module.finrank k (X i₂ ⟶ (DrinfeldCenter.forget C).obj (Y b)) *
          Module.finrank k (X i ⟶ X i₁ ⊗ X i₂) := by
  rw [← finrank_hom_forget h h0 hY hY0 (Y a ⊗ Y b) i]
  change Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj (Y a) ⊗
    (DrinfeldCenter.forget C).obj (Y b)) = _
  rw [finrank_hom_tensor_decomp_left h h0]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [finrank_hom_tensor_decomp_right h h0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i₂ _ => (mul_assoc _ _ _).symm

omit [Fintype ι] in
/-- **The forgetful functor and duals.** For an exact pairing `(T, T')` of the Drinfeld centre
and an exact pairing `(X i, x')` of `C`, the multiplicity of `x'` in the underlying object of
`T'`, counted by morphisms from `x'`, is the multiplicity of `X i` in the underlying object of
`T`. -/
theorem finrank_hom_forget_dual (h : IsSplitSemisimple k X) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    (T T' : DrinfeldCenter C) [ExactPairing T T'] (i : ι) (x' : C) [ExactPairing (X i) x'] :
    Module.finrank k (x' ⟶ (DrinfeldCenter.forget C).obj T') =
      Module.finrank k (X i ⟶ (DrinfeldCenter.forget C).obj T) := by
  let _ : ExactPairing ((DrinfeldCenter.forget C).obj T) ((DrinfeldCenter.forget C).obj T') :=
    CatLib.mapExactPairing (DrinfeldCenter.forget C) T T'
  rw [finrank_hom_dual (k := k) (X i) x' ((DrinfeldCenter.forget C).obj T)
    ((DrinfeldCenter.forget C).obj T')]
  exact (h.decomp _).some.finrank_hom_comm h.orth h.scalar h0 i

variable (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)] [RigidCategory C]
  [∀ i, HasBiproduct (summand X X' (X i))]

end Family

section SimpleClass

variable (k : Type w') [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable [AdmitsFusion k C] [AdmitsFusion k (DrinfeldCenter C)]

open Classical in
/-- **The forgetful functor preserves the unit.** The underlying object of the unit object of
the Drinfeld centre is the unit object of `C`: the class of the unit occurs once in it and no
other class occurs. -/
theorem forgetMult_unit (x : SimpleClass C) :
    forgetMult k (SimpleClass.unit (DrinfeldCenter C) k) x =
      if x = SimpleClass.unit C k then 1 else 0 := by
  have hC : AdmitsFusion k C := inferInstance
  have h := isSplitSemisimple_out k hC
  have hs := AdmitsTensor.simple_unit k (DrinfeldCenter C)
  have hs' := AdmitsTensor.simple_unit k C
  obtain ⟨e⟩ := SimpleClass.rep_iso (𝟙_ (DrinfeldCenter C))
  obtain ⟨e'⟩ := SimpleClass.rep_iso (𝟙_ C)
  have e₁ : (DrinfeldCenter.forget C).obj (SimpleClass.unit (DrinfeldCenter C) k).rep ≅
      (SimpleClass.unit C k).rep := (DrinfeldCenter.forget C).mapIso e ≪≫ e'.symm
  unfold forgetMult
  rw [(Linear.homCongr k (Iso.refl x.rep) e₁).finrank_eq]
  exact finrank_hom_family h.orth h.scalar (fun i => SimpleClass.id_out_ne_zero i) x
    (SimpleClass.unit C k)

/-- **The forgetful functor preserves duals.** The multiplicity of the dual class of `x` in the
underlying object of the dual class of `z` is the multiplicity of `x` in the underlying object
of `z`. -/
theorem forgetMult_dual (z : SimpleClass (DrinfeldCenter C)) (x : SimpleClass C) :
    forgetMult k (SimpleClass.dual k z) (SimpleClass.dual k x) = forgetMult k z x := by
  have hC : AdmitsFusion k C := inferInstance
  have h := isSplitSemisimple_out k hC
  obtain ⟨p⟩ := SimpleClass.exactPairing_dual k z
  obtain ⟨q⟩ := SimpleClass.exactPairing_dual k x
  exact finrank_hom_forget_dual h (fun i => SimpleClass.id_out_ne_zero i) z.rep
    (SimpleClass.dual k z).rep x (SimpleClass.dual k x).rep

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (DrinfeldCenter C))]

/-- **The forgetful functor is monoidal, on multiplicities.** For classes `z`, `z'` of simple
objects of the Drinfeld centre and a class `x` of simple objects of `C`: the sum over the classes
`w` of the centre of the fusion multiplicity of `w` in `z ⊗ z'` times the multiplicity of `x` in
the underlying object of `w` is the sum over the classes `x₁`, `x₂` of `C` of their
multiplicities in the underlying objects of `z` and `z'` times the fusion multiplicity of `x` in
`x₁ ⊗ x₂`. -/
theorem sum_fusionCoeff_mul_forgetMult (z z' : SimpleClass (DrinfeldCenter C))
    (x : SimpleClass C) :
    ∑ w, fusionMultiplicity k z.rep z'.rep w.rep * forgetMult k w x =
      ∑ x₁ : SimpleClass C, ∑ x₂ : SimpleClass C,
        forgetMult k z x₁ * forgetMult k z' x₂ * fusionMultiplicity k x₁.rep x₂.rep x.rep := by
  have hC : AdmitsFusion k C := inferInstance
  have hZ : AdmitsFusion k (DrinfeldCenter C) := inferInstance
  exact sum_finrank_hom_tensor_mul_forget (isSplitSemisimple_out k hC)
    (fun i => SimpleClass.id_out_ne_zero i) (isSplitSemisimple_out k hZ)
    (fun a => SimpleClass.id_out_ne_zero a) z z' x

end SimpleClass

end CenterInduction
