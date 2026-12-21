/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:26:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.TensorCategory.Pivotal.SimpleLifts
public import CatLib.TensorCategory.Pivotal.PairMultiplicity
public import CatLib.TensorCategory.Sphericalization.SphericalDescent

/-! # A spherical structure on pointed fusion categories

Normalize the comparison with the double dual at each simple so its quantum
dimension is one. Tensor products of pointed simples are simple, so the
uniqueness of this normalization makes the extended comparison monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CatLib.FusionCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

private theorem trace_one_simple (i : SimpleClass C) :
    ∃ s : i.rep ≅ (doubleDual C).obj i.rep, quantumDimension k s.hom = 1 := by
  let e := FusionCenter.simpleDoubleDualIso k i
  let d := quantumDimension k e.hom
  have hn : d ≠ 0 := simple_quantumDimension_ne_zero k e
  refine ⟨FusionCenter.scaleIso k e d⁻¹ (inv_ne_zero hn), ?_⟩
  change FusionCenter.quantumDimensionLinear k i.rep (d⁻¹ • e.hom) = 1
  rw [map_smul]
  exact inv_mul_cancel₀ hn

/-- A pointed fusion category admits a spherical pivot for which all
simple objects have dimension one. -/
theorem pointed_spherical_over (h : IsPointedTensorCategory (C := C)) :
    ∃ p : PivotalStructure C, p.IsSpherical ∧ ∀ (X : C) [Simple X], pivotalDimension k p X = 1 := by
  -- Extend the trace-one comparison from simple representatives.
  choose s hs using fun i : SimpleClass C => trace_one_simple k i
  obtain ⟨j, hj⟩ := exists_natIso_extending_simples k (F := doubleDual C) s
  have dim (X : C) [Simple X] : quantumDimension k (j.hom.app X) = 1 := by
    let e := SimpleClass.repOfIso X
    have eq := FusionCenter.quantumDimension_conjugate k e
      (j.hom.app _) (j.hom.app _) (j.hom.naturality e.hom)
    change quantumDimension k (j.hom.app (SimpleClass.of X).rep) = _ at eq
    rw [hj, hs] at eq
    exact eq.symm

  -- Tensoring by an invertible simple preserves simplicity. The product
  -- of two normalized comparisons is therefore the normalized comparison.
  let p := pivotal_of_tensor_simples_over k j (fun i l => by
    let := (h i.rep inferInstance).isEquivalence_tensorLeft
    let : Simple (i.rep ⊗ l.rep) := simple_obj (tensorLeft i.rep) l.rep
    refine FusionCenter.simpleLift_eq_of_trace_one k (X := i.rep ⊗ l.rep) (j.app _)
      ((j.app i.rep ⊗ᵢ j.app l.rep) ≪≫ doubleDualTensor _ _) (dim (i.rep ⊗ l.rep)) ?_
    change quantumDimension k ((j.hom.app i.rep ⊗ₘ j.hom.app l.rep) ≫ _) = 1
    exact (quantumDimension_tensor k (X := i.rep) (Y := l.rep) _ _).trans
      (by rw [dim, dim, one_mul]))
  have dims (X : C) [Simple X] : pivotalDimension k p X = 1 := dim X
  refine ⟨p, ?_, dims⟩
  -- A biproduct and its dual have the same number of dimension-one summands.
  intro X
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (i : Fin n) : Simple (V i) := hV i
  let (i : Fin n) : Simple ((V i)ᘁ : C) := simple_rightDual k _
  let e' := (dualIso e).symm ≪≫ rightDualBiproductIso V
  apply (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
  change pivotalDimension k p X = pivotalDimension k p (Xᘁ : C)
  have iso {A B : C} (t : A ≅ B) : pivotalDimension k p A = pivotalDimension k p B :=
    congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (pivotalDimension_iso p t)
  rw [iso e, iso e', pivotalDimension_biproduct, pivotalDimension_biproduct]
  simp only [dims]

end

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A pointed complex fusion category admits a spherical pivot for which all
simple objects have dimension one. -/
theorem pointed_spherical (h : IsPointedTensorCategory (C := C)) :
    ∃ p : PivotalStructure C, p.IsSpherical ∧ ∀ (X : C) [Simple X], pivotalDimension ℂ p X = 1 :=
  pointed_spherical_over ℂ h

end CatLib
