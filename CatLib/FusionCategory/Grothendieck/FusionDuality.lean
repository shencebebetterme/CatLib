/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionRing
public import CatLib.TensorCategory.Semisimple.SemisimpleDuality
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Duality of the simple-object basis -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical

namespace CatLib

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A map out of a finite biproduct is determined linearly by its restrictions to
the individual summands `V i`. -/
def homFromBiproductLinearEquiv {n : ℕ} (V : Fin n → C) (Z : C) :
    (⨁ V ⟶ Z) ≃ₗ[k] ((i : Fin n) → V i ⟶ Z) where
  toFun f i := biproduct.ι V i ≫ f
  invFun f := biproduct.desc f
  left_inv f := by ext i; simp
  right_inv f := by funext i; simp
  map_add' f g := by funext i; simp
  map_smul' r f := by funext i; simp

variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]

section Multifusion
variable [IsMultifusionCategory k C]

include k in
/-- Duality preserves simplicity. No assumption on the splitting field is needed. -/
theorem simple_rightDual (X : C) [Simple X] : Simple (Xᘁ) := by
  let := MultitensorCategory.ofExisting k C
  exact simple_rightDual_of_simple k X

/-- The dual index of `i` is the isomorphism class of the right dual of its
representative (the book's left dual). -/
def fusionDualClass (i : SimpleClass C) : SimpleClass C :=
  letI := AdmitsMultitensor.ofExisting k C
  SimpleClass.dualWith k i

/-- The canonical representative is isomorphic to the specified right dual. -/
def fusionDualClassRepIso (i : SimpleClass C) : (fusionDualClass k i).rep ≅ (i.repᘁ : C) :=
  @SimpleClass.repOfIso _ _ _ (i.repᘁ) (simple_rightDual k i.rep)

/-- Compute duality on simple classes in the fusion basis. -/
theorem SimpleClass.dual_eq_fusionDualClass [AdmitsMultitensor k C] (i : SimpleClass C) :
    SimpleClass.dual k i = fusionDualClass k i :=
  SimpleClass.dual_eq_dualWith k i

variable [IsAlgClosed k]

/-- For a simple `Z`, counting its summands in `A` gives the dimension of Hom
in either direction. Each side adds one for each isomorphic simple summand of `A`. -/
theorem simple_hom_finrank_swap (Z A : C) [Simple Z] :
    Module.finrank k (Z ⟶ A) = Module.finrank k (A ⟶ Z) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) A
  let (j : Fin n) : Simple (V j) := hV j
  refine (hom_finrank_map_of_decomposition k e (𝟭 C) Z).trans ?_
  rw [((Linear.homCongr k e (Iso.refl Z)).trans (homFromBiproductLinearEquiv k V Z)).finrank_eq,
    Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  change Module.finrank k (Z ⟶ V i) = _
  rw [finrank_hom_simple_simple, finrank_hom_simple_simple]
  congr 1
  exact propext ⟨Nonempty.map Iso.symm, Nonempty.map Iso.symm⟩

/-- Left multiplication by the dual is transpose to left multiplication by `X`.
Rigidity moves the simple source across the tensor product; semisimplicity reverses Hom dimensions. -/
theorem fusionMatrix_rightDual (X : C) : fusionMatrix k (Xᘁ) = (fusionMatrix k X).transpose := by
  ext i j
  exact (simple_hom_finrank_swap k i.rep ((Xᘁ) ⊗ j.rep)).trans
    (tensorLeftHomLinearEquiv k j.rep X (Xᘁ) i.rep).finrank_eq

variable [Fintype (SimpleClass C)]

/-- Taking the dual of a basis element transposes its regular representation matrix. -/
theorem simpleFusionMatrix_dual (i : SimpleClass C) :
    simpleFusionMatrix k (fusionDualClass k i) = (simpleFusionMatrix k i).transpose := by
  let e := fusionDualClassRepIso k i
  ext r j
  change (fusionMultiplicity k (fusionDualClass k i).rep j.rep r.rep : ℤ) =
    (fusionMultiplicity k i.rep r.rep j.rep : ℤ)
  congr 1
  refine (fusionMultiplicity_congr k e (Iso.refl _) (Iso.refl _)).trans ?_
  exact congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℕ ↦ M r j)
    (fusionMatrix_rightDual k i.rep)

/-- The dual index is involutive because transposing twice fixes each matrix and
distinct simple matrices are linearly independent. -/
theorem fusionDualClass_involutive : Function.Involutive (fusionDualClass (C := C) k) := by
  intro i
  apply (simpleFusionMatrix_linearIndependent k).injective
  rw [simpleFusionMatrix_dual, simpleFusionMatrix_dual, Matrix.transpose_transpose]

/-- Transposition preserves the integral span of the simple fusion matrices. -/
theorem fusionMatrixAlgebra_transpose_mem {x : Matrix (SimpleClass C) (SimpleClass C) ℤ}
    (hx : x ∈ fusionMatrixAlgebra k) : x.transpose ∈ fusionMatrixAlgebra k := by
  let S := Submodule.span ℤ (Set.range (simpleFusionMatrix (C := C) k))
  change x.transpose ∈ S
  change x ∈ S at hx
  induction hx using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨i, rfl⟩ := hm
    rw [← simpleFusionMatrix_dual]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx => exact S.smul_mem r hx

/-- Transposition extends categorical duality to an additive equivalence of the
integral fusion ring with its opposite. -/
def fusionRingAnti : fusionMatrixAlgebra (C := C) k ≃+* (fusionMatrixAlgebra (C := C) k)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨x.val.transpose, fusionMatrixAlgebra_transpose_mem k x.property⟩
  invFun x := ⟨x.unop.val.transpose, fusionMatrixAlgebra_transpose_mem k x.unop.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := MulOpposite.unop_injective (Subtype.ext rfl)
  map_add' _ _ := MulOpposite.unop_injective (Subtype.ext rfl)
  map_mul' x y := MulOpposite.unop_injective (Subtype.ext (Matrix.transpose_mul x.val y.val))

/-- The transpose anti-isomorphism carries each simple basis element to its dual. -/
theorem fusionRingAnti_basis (i : SimpleClass C) :
    ((fusionRingAnti k) (fusionClassBasis k i)).unop = fusionClassBasis k (fusionDualClass k i) := by
  apply Subtype.ext
  change (fusionClassBasis k i).val.transpose = (fusionClassBasis k (fusionDualClass k i)).val
  rw [fusionClassBasis_val, fusionClassBasis_val, simpleFusionMatrix_dual]

end Multifusion

variable [IsAlgClosed k] [IsFusionCategory k C] [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
/-- The tensor unit is fixed by duality on the simple labels. -/
theorem fusionDualClass_unit : fusionDualClass k (fusionUnitClass (C := C) k) = fusionUnitClass k := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  apply (simpleFusionMatrix_linearIndependent k).injective
  rw [simpleFusionMatrix_dual, simpleFusionMatrix_unit, Matrix.transpose_one]

/-- The coefficient of the tensor unit in `i ⊗ j` detects the duality pairing. -/
theorem fusionMultiplicity_unit (i j : SimpleClass C) :
    (fusionMultiplicity k i.rep j.rep (fusionUnitClass (C := C) k).rep : ℤ) =
    if i = fusionDualClass k j then 1 else 0 := by
  have e := congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℤ ↦
    M j (fusionUnitClass (C := C) k)) (simpleFusionMatrix_dual k i)
  change simpleFusionMatrix k i (fusionUnitClass k) j = _
  change simpleFusionMatrix k (fusionDualClass k i) j (fusionUnitClass k) =
    simpleFusionMatrix k i (fusionUnitClass k) j at e
  rw [← e, simpleFusionMatrix_unitColumn]
  congr 1
  exact propext ⟨fun h ↦ by rw [h, fusionDualClass_involutive k],
    fun h ↦ by rw [h, fusionDualClass_involutive k]⟩

/-- The unit-support functional selects the unique basis vector of the tensor unit. -/
theorem fusion_tau_basis (i : SimpleClass C) :
    (fusionPositiveBasis k).tau (fusionClassBasis k i) =
    if i = fusionUnitClass k then 1 else 0 := by
  change (fusionPositiveBasis k).tau ((fusionPositiveBasis k).basis i) = _
  rw [PositiveBasis.tau_basis]
  change (if (fusionClassBasis k).repr 1 i = 0 then 0 else 1) = _
  rw [← fusionClassBasis_unit (C := C) k, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = fusionUnitClass k <;> simp [h, Ne.symm, eq_comm]

/-- The two properties of a based ring in 3.1.3 specialize to tensor duality and
the multiplicity of the unit. This supplies the associated based ring of a fusion
category over an algebraically closed field (4.9.1). -/
def fusionBasedRingData : BasedRingData (SimpleClass C) (fusionMatrixAlgebra (C := C) k) where
  toPositiveBasis := fusionPositiveBasis k
  dual := (fusionDualClass_involutive (C := C) k).toPerm _
  dual_involutive := fusionDualClass_involutive k
  anti := fusionRingAnti k
  anti_basis := fusionRingAnti_basis k
  tau_mul i j := by
    change (fusionPositiveBasis k).tau (fusionClassBasis k i * fusionClassBasis k j) =
      if i = fusionDualClass k j then 1 else 0
    rw [fusionClassBasis_mul, map_sum]
    simp only [map_smul, fusion_tau_basis, smul_ite, zsmul_one, Int.cast_id, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact fusionMultiplicity_unit k i j

/-- There are finitely many simples and the tensor unit is a basis element, so
the based ring just constructed is a fusion ring in the sense of Chapter 3. -/
theorem fusionBasedRingData_isFusion : (fusionBasedRingData (C := C) k).IsFusion :=
  ⟨inferInstanceAs (Finite (SimpleClass C)), ⟨fusionUnitClass k, fusionClassBasis_unit k⟩⟩

end CatLib
