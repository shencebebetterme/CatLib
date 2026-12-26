/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Morphisms of the Drinfeld centre of a spherical fusion category of non-zero dimension are
von Neumann regular.
-/
public import CatLib.TensorCategory.Center.Fusion.Laws
public import CatLib.FusionCategory.Dimension.SquaredNorm.Fusion
public import CatLib.TensorCategory.Semisimple.Spherical

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The Drinfeld centre of a spherical fusion category is a fusion category -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace CatLib.TensorCategory

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Every morphism of a semisimple locally finite category over a field `k` that has kernels is
von Neumann regular: each object is a direct sum of finitely many simple objects, and a
non-zero morphism between simple objects is an isomorphism. -/
theorem exists_comp_comp_eq_of_isSemisimple [HasKernels C] [AdmitsLocallyFinite k C]
    [HasSimpleBiproducts C] {A B : C} (f : A ⟶ B) : ∃ g : B ⟶ A, f ≫ g ≫ f = f := by
  refine SemisimpleAbelian.exists_regular_of_schur (fun S : C => Simple S)
    (fun hS hT t ht => ?_) (fun X => ?_) f
  · have := hS
    have := hT
    exact isIso_of_hom_simple ht
  · obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := CatLib.HasSimpleBiproducts.decompose X
    exact SemisimpleAbelian.exists_cover_of_bicone _ b hb e hS

end Semisimple

section Family

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- The chosen representatives of the isomorphism classes of simple objects of a fusion category
over an algebraically closed field form a split semisimple family: there are no non-zero
morphisms between different representatives, their endomorphisms are scalars, and every object
is a finite direct sum of representatives. -/
theorem isSplitSemisimple_out (hC : AdmitsFusion k C) :
    CenterInduction.IsSplitSemisimple k (fun a : SimpleClass C => a.rep) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (AdmitsLocallyFinite.bijective_algebraMap_end k X).2 f
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  exact ⟨SimpleClass.homOrthogonal_out, fun i f => hsplit _ inferInstance f,
    fun Z => nonempty_decomposition_out k Z⟩

end Family

namespace Center
open CategoryTheory.Center

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalStructure C] [TraceSpherical C]

/-- **Regularity of the Drinfeld centre.** Let `C` be a spherical fusion category over an
algebraically closed field such that the sum of the squares of the dimensions of its simple
objects, one from each isomorphism class, is not zero. Then for every morphism `φ` of the
Drinfeld centre of `C` there is a morphism `ψ` of the centre with `φ ≫ ψ ≫ φ = φ`. -/
theorem exists_comp_comp_eq_of_isFusion (hC : AdmitsFusion k C)
    (hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0)
    {A B : Center C} (φ : A ⟶ B) : ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := AdmitsTensor.unit_scalars
  have hsimple : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (AdmitsLocallyFinite.bijective_algebraMap_end k X).2 f
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let s : SimpleClass C → C := fun a => a.rep
  let s' : SimpleClass C → C := fun a => (a.rep)ᘁ
  let _ : ∀ i, ExactPairing (s' i) (s i) := fun i => ChosenPivotal.leftDualPairing (s i)
  have hd : ∀ i, Pivotal.leftTrace (s i) (s' i) (𝟙 _) =
      ChosenPivotal.scalarRightDim k (s i) • 𝟙 _ := by
    intro i
    rw [← ChosenPivotal.rightTrace_eq]
    exact (endScalar_smul_id_eq hunit _).symm
  have hd' : ∀ i, Pivotal.rightTrace (s i) (s' i) (𝟙 _) =
      ChosenPivotal.scalarRightDim k (s i) • 𝟙 _ := by
    intro i
    rw [← ChosenPivotal.leftTrace_eq, ChosenPivotal.trace_eq]
    exact (endScalar_smul_id_eq hunit _).symm
  have hsum : ∑ i, ChosenPivotal.scalarRightDim k (s i) * ChosenPivotal.scalarRightDim k (s i) ≠ 0 := by
    intro h0
    apply hdim
    unfold ChosenPivotal.categoryDim
    rw [finsum_eq_sum_of_fintype, ← h0]
    exact Finset.sum_congr rfl fun i _ => sq _
  exact CenterAveraging.exists_comp_comp_eq s s' _ hd SimpleClass.homOrthogonal_out
    (fun i f => hsplit _ inferInstance f) (fun i => SimpleClass.id_out_ne_zero i)
    ⟨SimpleClass.of (𝟙_ C), SimpleClass.rep_iso (𝟙_ C)⟩
    (fun Z => nonempty_decomposition_out k Z) _ hd' hsum
    (fun f => exists_comp_comp_eq_of_isSemisimple k f) φ

end Center

namespace Center
open CategoryTheory.Center

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalStructure C] [TraceSpherical C]

/-- **The Drinfeld centre of a spherical fusion category is a fusion category.** Let `C` be a
spherical fusion category over an algebraically closed field such that the sum of the squares of
the dimensions of its simple objects, one from each isomorphism class, is not zero. Then the
Drinfeld centre of `C` is a fusion category (Müger, *From subfactors to categories and
topology II*, Theorem 3.16 and Theorem 1.2 (i), (ii)). -/
theorem isFusion_of_isFusion (hC : AdmitsFusion k C)
    (hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0) :
    AdmitsFusion k (Center C) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hreg : ∀ {A B : Center C} (φ : A ⟶ B), ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ :=
    fun φ => exists_comp_comp_eq_of_isFusion k hC hdim φ
  have h := isSplitSemisimple_out k hC
  have hhom : ∀ A B : C, Module.Finite k (A ⟶ B) := fun A B => AdmitsLocallyFinite.finite_hom A B
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := AdmitsTensor.unit_scalars
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact isFusion_of_regular h hhom hreg hunit

end Center

namespace Center
open CategoryTheory.Center

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [AdmitsFusion k C]

include k in
/-- **Regularity of the Drinfeld centre in characteristic zero.** Let `C` be a fusion category
over an algebraically closed field of characteristic zero; no pivotal structure is assumed.
Then for every morphism `φ` of the Drinfeld centre of `C` there is a morphism `ψ` of the centre
with `φ ≫ ψ ≫ φ = φ`. The averaging argument is applied to the representatives of the classes
of simple objects with the two-sided duals given by isomorphisms with their double duals; the
sum of the products of their left and right dimensions is not zero by
`CatLib.TensorCategory.sum_endScalar_quantumTrace_mul_ne_zero`. -/
theorem exists_comp_comp_eq_of_isFusion_of_charZero {A B : Center C} (φ : A ⟶ B) :
    ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  classical
  obtain ⟨R⟩ := AdmitsMultitensor.hasDuals (k := k) (C := C)
  have hC : AdmitsFusion k C := inferInstance
  have hsimple : Simple (𝟙_ C) := AdmitsTensor.simple_unit k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := AdmitsTensor.unit_scalars
  have hne : ∀ a : SimpleClass C, Nonempty (a.rep ≅ ((a.repᘁ : C)ᘁ : C)) := fun a =>
    nonempty_iso_rightDual_rightDual k a.rep
  let ψ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C) := fun a => (hne a).some
  let s' : SimpleClass C → C := fun a => (a.rep)ᘁ
  let _ : ∀ i : SimpleClass C, ExactPairing (s' i) i.rep := fun i => exactPairingCongrRight (ψ i)
  have hd : ∀ i : SimpleClass C, Pivotal.leftTrace i.rep (s' i) (𝟙 _) =
      endScalar k (quantumTraceToDoubleDual ((ψ i).invᘁ)) • 𝟙 _ := by
    intro i
    rw [quantumTrace_mate_inv_eq_leftTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hd' : ∀ i : SimpleClass C, Pivotal.rightTrace i.rep (s' i) (𝟙 _) =
      endScalar k (quantumTraceToDoubleDual (ψ i).hom) • 𝟙 _ := by
    intro i
    rw [quantumTrace_hom_eq_rightTrace]
    exact (endScalar_smul_id_eq hunit _).symm
  have hsum : ∑ i : SimpleClass C, endScalar k (quantumTraceToDoubleDual ((ψ i).invᘁ)) *
      endScalar k (quantumTraceToDoubleDual (ψ i).hom) ≠ 0 := by
    have := sum_endScalar_quantumTrace_mul_ne_zero k ψ
    simpa only [mul_comm] using this
  exact exists_comp_comp_eq_of_dim_ne_zero s' (isSplitSemisimple_out k hC)
    (fun i => SimpleClass.id_out_ne_zero i)
    ⟨SimpleClass.of (𝟙_ C), SimpleClass.rep_iso (𝟙_ C)⟩ _ _ hd hd' hsum φ

/-- **The Drinfeld centre of a fusion category in characteristic zero is a fusion category.**
Let `C` be a fusion category over an algebraically closed field of characteristic zero; no
pivotal structure is assumed. Then the Drinfeld centre of `C` is a fusion category. -/
theorem isFusion_of_isFusion_of_charZero : AdmitsFusion k (Center C) := by
  obtain ⟨R⟩ := AdmitsMultitensor.hasDuals (k := k) (C := C)
  have hC : AdmitsFusion k C := inferInstance
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_out k hC
  have hhom : ∀ A B : C, Module.Finite k (A ⟶ B) := fun A B => AdmitsLocallyFinite.finite_hom A B
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := AdmitsTensor.unit_scalars
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact isFusion_of_regular h hhom (fun φ => exists_comp_comp_eq_of_isFusion_of_charZero k φ)
    hunit

end Center

end CatLib.TensorCategory
