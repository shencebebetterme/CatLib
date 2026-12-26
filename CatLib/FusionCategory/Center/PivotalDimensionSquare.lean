/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:53:38 +08:00
-/
module

public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.TensorCategory.Pivotal.Trace
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Center.Fusion

/-! # The intrinsic dimension of the center of a pivotal fusion category

In the pivotal step of EGNO 9.3.4, one factor must be evaluated on the dual
simple if the pivotal structure is not spherical. Restriction and its adjoint
relate the corresponding weighted sums without identifying these two dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

omit [IsAlgClosed k] in
/-- A squared norm from a pivotal comparison is the product of the dimensions of X and X*. -/
theorem squaredNorm_pivotal (p : PivotalStructure C) (X : C) :
    squaredNormOfIso k (p.iso.app X) = pivotalDimension k p X * pivotalDimension k p (Xᘁ : C) := by
  rw [squaredNormOfIso_eq]
  change _ * _ = _ * quantumDimension k (p.iso.hom.app (Xᘁ : C))
  rw [pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) X]
  rfl

variable [Fintype (SimpleClass C)]

/-- The character on dual objects sums over the multiplicities of the original simples. -/
theorem pivotalDimension_dual_sum (p : PivotalStructure C) (X : C) :
    pivotalDimension k p (Xᘁ : C) =
      ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X) : k) * pivotalDimension k p (i.repᘁ : C) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (j : Fin n) : Simple (V j) := hV j
  rw [← sum_simple_weights k e (fun i => pivotalDimension k p (i.repᘁ : C))]
  let d := (dualIso e).symm ≪≫ rightDualBiproductIso V
  refine (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (pivotalDimension_iso p d)).trans ?_
  change pivotalDimension k p (⨁ fun j => (V j)ᘁ) = _
  rw [pivotalDimension_biproduct]
  exact Finset.sum_congr rfl fun j _ => congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (pivotalDimension_iso p (dualIso (SimpleClass.repOfIso (V j))))

/-- A pivotal structure computes the intrinsic dimension for every choice of simple comparisons. -/
theorem categoricalDimOfIso_eq_pivotal_sum (p : PivotalStructure C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso k s =
      ∑ i : SimpleClass C, pivotalDimension k p i.rep * pivotalDimension k p (i.repᘁ : C) := by
  rw [categoricalDimOfIso_independent k s (fun i => p.iso.app i.rep)]
  unfold categoricalDimOfIso
  exact Finset.sum_congr (by ext; simp) fun i _ => squaredNorm_pivotal k p i.rep

section Center
variable [IsFusionCategory k (Center C)]
omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
/-- Forgetting the center takes the canonical pivotal trace to the original pivotal trace. -/
theorem pivotalDimension_centerPivotal (p : PivotalStructure C) (Z : Center C) :
    pivotalDimension k (centerPivotal p) Z = pivotalDimension k p Z.1 := by
  let a := pivotalDimension k (centerPivotal p) Z
  have hz := (TensorCategory.unitEndEquiv (k := k) (C := Center C)).apply_symm_apply ((centerPivotal p).dim Z)
  change algebraMap k (End (𝟙_ (Center C))) a = _ at hz
  rw [Algebra.algebraMap_eq_smul_one] at hz
  have hh := congrArg (fun t : End (𝟙_ (Center C)) => t.asHom.f) hz
  change a • 𝟙 (𝟙_ C) = (p.dim Z.1).asHom at hh
  apply (TensorCategory.unitEndEquiv (k := k) (C := C)).injective
  change _ = (TensorCategory.unitEndEquiv (k := k) (C := C)) ((TensorCategory.unitEndEquiv (k := k) (C := C)).symm _)
  rw [AlgEquiv.apply_symm_apply]
  change algebraMap k (End (𝟙_ C)) a = _
  rw [Algebra.algebraMap_eq_smul_one]
  exact End.ext hh

variable [Fintype (SimpleClass (Center C))]

/-- The pivotal case of (9.8), without any sphericality hypothesis or relation between the
two dimensions of one simple. The center need only be fusion for the simple sums to exist. -/
theorem pivotal_center_dimension_square (p : PivotalStructure C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ b : SimpleClass (Center C), b.rep ≅ (doubleDual (Center C)).obj b.rep) :
    categoricalDimOfIso k t = (categoricalDimOfIso k s)^2 := by
  let := FusionCategory.ofExisting k (Center C)
  let F := Center.forget C
  let I := (inductionAdjunction (C := C) k).1
  let adj : F ⊣ I := (inductionAdjunction k).2
  let d (V : C) := pivotalDimension k p V
  let m (i : SimpleClass C) (b : SimpleClass (Center C)) : k := (restrictionCoeff k F i b : ℕ)
  let D := ∑ i : SimpleClass C, d i.rep * d (i.repᘁ : C)
  have restrict (b : SimpleClass (Center C)) : d ((F.obj b.rep)ᘁ : C) = ∑ i, m i b * d (i.repᘁ : C) :=
    pivotalDimension_dual_sum k p _
  have ind (i : SimpleClass C) : ∑ b : SimpleClass (Center C), m i b * d (F.obj b.rep) = D * d i.rep := by
    have ex := pivotalDimension_sum_simples k (centerPivotal p) (I.obj i.rep)
    simp_rw [pivotalDimension_centerPivotal, adjoint_multiplicity k adj] at ex
    refine ex.symm.trans ?_
    change pivotalDimension k p (inductionEnd i.rep) = _
    simpa only [pivotalCharacterOver_of] using character_induction_over k (pivotalCharacterOver k p) i.rep
  rw [categoricalDimOfIso_eq_pivotal_sum k (centerPivotal p), categoricalDimOfIso_eq_pivotal_sum k p]
  simp_rw [pivotalDimension_centerPivotal]
  change (∑ b : SimpleClass (Center C), d (F.obj b.rep) * d ((F.obj b.rep)ᘁ : C)) = D^2
  simp_rw [restrict, Finset.mul_sum]
  rw [Finset.sum_comm, pow_two]
  calc _ = ∑ i : SimpleClass C, (∑ b : SimpleClass (Center C), m i b * d (F.obj b.rep)) * d (i.repᘁ : C) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ => by ring
       _ = D * D := by simp_rw [ind, mul_assoc]; rw [← Finset.mul_sum]

end Center
end CatLib.FusionCenter
