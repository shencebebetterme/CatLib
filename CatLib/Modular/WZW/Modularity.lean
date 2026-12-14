module

public import CatLib.Modular.WZW.Level
public import CatLib.TensorCategory.Ribbon.AlcoveRibbon

/-! # Modularity from the Weyl formula for Hopf links

The categorical input is an alcove decomposition for a rigid additive
tilting family in a ribbon category. The representation-theoretic input
is a formula in the ambient category for the trace of the double
braiding, with a common scale. Regular-orbit orthogonality then proves
modularity of the quotient. No modularity or fusion hypothesis on the
ambient category is used.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type} {r : RibbonStructure C}

namespace AlcoveData
variable (d : AlcoveData r Λ) [HasFiniteBiproducts d.family.FullSubcategory]
  [d.family.IsMonoidal] [Finite (Subtype d.inside)] (h : d.Labels)
  (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)

/-- An invertible matrix of scaled Hopf links proves modularity. The
common normalization factor need not be proved nonzero separately. -/
theorem isModular_of_trace {J : Type*} [Fintype J] [DecidableEq J]
    (e : Subtype d.inside ≃ J) (a : ℂ) (M : Matrix J J ℂ)
    (trace : ∀ i j : Subtype d.inside,
      a • (r.trace (doubleBraiding (d.T i) (d.T j)).hom).asHom = M (e i) (e j) • 𝟙 (𝟙_ C))
    (hu : IsUnit M) : letI := d.ribbonFusion h hd
      (RibbonCategory.ribbon (C := d.Quotient)).IsModular ℂ := by
  let := d.ribbonFusion h hd
  let R := RibbonCategory.ribbon (C := d.Quotient)
  let : Finite (SimpleClass d.Quotient) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass d.Quotient)
  let := Fintype.ofFinite (Subtype d.inside)
  have hS := d.smul_sMatrix_eq h hd a (M.submatrix e e) trace
  have nz := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_submatrix_equiv e e).mpr hu) |>.ne_zero
  rw [← hS, Matrix.det_smul, Matrix.det_submatrix_equiv_self] at nz
  exact right_ne_zero_of_mul nz

end AlcoveData

namespace WZW.LevelForm
open LieTheory.Affine
variable {ι M V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
    {P : RootPairing ι ℝ M V} [P.IsRootSystem] [Finite ι] [Nonempty ι]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (F : LevelForm P) (b : P.Base) (κ : ℕ) (hκ : 0 < κ)
    [Fintype (Weyl P)] [Fintype (F.GroupAt κ)]
    (d : AlcoveData r Λ) [HasFiniteBiproducts d.family.FullSubcategory]
    [d.family.IsMonoidal] (h : d.Labels)
    (hd : ∀ {X : C}, d.tilting X → d.tilting (ᘁX) ∧ d.tilting Xᘁ)
    (e : Subtype d.inside ≃ Interior P b F.lattice κ) (m : ℕ) (a : ℂ)
    (trace : ∀ i j : Subtype d.inside,
      a • (r.trace (doubleBraiding (d.T i) (d.T j)).hom).asHom =
        F.matrix b κ m (e i) (e j) • 𝟙 (𝟙_ C))

/-- BK 3.3.20. An identification of the inside labels with the shifted
alcove and the Weyl formula for ambient Hopf links give an MTC on the
tilting trace quotient. Finite rank follows from the level lattice. -/
@[instance_reducible] def modular : ModularTensorCategory ℂ d.Quotient := by
  letI := F.finite_interior b κ hκ
  letI := Fintype.ofFinite (Interior P b F.lattice κ)
  letI : Finite (Subtype d.inside) := Finite.of_equiv _ e.symm
  letI := d.ribbonFusion h hd
  exact ModularFusionCategory.ofModular ℂ
    (d.isModular_of_trace h hd e a _ trace (F.matrix_isUnit b κ hκ m))

/-- The chosen categorical S-matrix in alcove order equals the Weyl
transform after multiplication by the common scale `a`. -/
theorem normalizedS_eq :
    letI := F.modular b κ hκ d h hd e m a trace
    a • ((RibbonCategory.ribbon (C := d.Quotient)).sMatrix ℂ).submatrix
      (d.simpleEquiv h) (d.simpleEquiv h) = (F.matrix b κ m).submatrix e e := by
  let := F.finite_interior b κ hκ
  let : Finite (Subtype d.inside) := Finite.of_equiv _ e.symm
  exact d.smul_sMatrix_eq h hd a _ trace

end WZW.LevelForm
end CatLib
end
