/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:29:44 +08:00
-/
module

public import CatLib.FusionCategory.Witt.CenterPositivityTrace
public import CatLib.FusionCategory.Witt.Positive
public import CatLib.FusionCategory.Center.CanonicalLagrangian
public import CatLib.FusionCategory.Dimension.LagrangianExtension

/-! # Pseudo-unitarity of a Drinfeld center and of its base

In a positive ribbon category, every connected étale algebra has trivial
twist. Apply this to the canonical algebra `L = I(𝟙)` of `Z(B)`. Its
ribbon dimension is then its Drinfeld trace, which computes the intrinsic
paired dimension of `B`. Positivity also identifies this scalar with
`FPdim(L) = FPdim(B)`, without first choosing a pivot on `B`.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §§7.16,
9.4, for center dimensions and pseudo-unitarity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {r : RibbonStructure C} (h : PositiveRibbon r)

include h in
/-- The equality `dimᵣ(V) = FPdim(V)` extends from simple objects to every
object by additivity of the pivotal trace. -/
theorem PositiveRibbon.dimension_eq_fpDim (V : C) :
    ribbonTrace ℂ r V (𝟙 V) = (fusionFPDim ℂ V : ℂ) := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [ribbonTrace_id_eq_pivotalDimension, pivotalDimension_sum_simples, fusionFPDim_sum_simples,
    Complex.ofReal_sum]
  unfold PositiveRibbon at h
  simp only [h, Complex.ofReal_mul, Complex.ofReal_natCast]

include h in
/-- In a positive ribbon category each connected étale algebra is twist-free,
`θ_A = id_A`. -/
theorem PositiveRibbon.twist_eq_id {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A) :
    r.θ.hom.app A = 𝟙 A := by
  apply ha.twist_eq_id_of_dimension_ne_zero r
  rw [h.dimension_eq_fpDim, Complex.ofReal_ne_zero]
  exact (LocalModules.fpDim_pos_of_connectedEtale ℂ ha).ne'

end

section
variable (k : Type*) [Field k] [IsAlgClosed k] {B : Type*} [Category* B]
    [FusionCategory k B] [IsFusionCategory k (Center B)]

omit [IsAlgClosed k] in
/-- Forgetting the center preserves the scalar Drinfeld trace, computed
from the half-braiding on the underlying object. -/
theorem drinfeldDimension_underlying (Z : Center B) :
    quantumDimension k (drinfeldIso Z).hom = quantumDimension k (centerDrinfeld Z) := by
  let a := quantumDimension k (drinfeldIso Z).hom
  have hz := (TensorCategory.unitEndEquiv (Center B) k).apply_symm_apply
    (leftQuantumTrace (drinfeldIso Z).hom)
  change algebraMap k (End (𝟙_ (Center B))) a = _ at hz
  rw [Algebra.algebraMap_eq_smul_one] at hz
  have h := congrArg (fun z : End (𝟙_ (Center B)) => z.asHom.f) hz
  change a • 𝟙 (𝟙_ B) = (leftQuantumTrace (drinfeldIso Z).hom.f).asHom at h
  rw [centerDrinfeldIso_underlying] at h
  apply (TensorCategory.unitEndEquiv B k).injective
  unfold quantumDimension
  rw [AlgEquiv.apply_symm_apply]
  change (algebraMap k (End (𝟙_ B))) a = _
  rw [Algebra.algebraMap_eq_smul_one]
  exact End.ext h

/-- The canonical algebra `I(𝟙)` has Drinfeld trace equal to the sum of
squared norms of the simple objects of the base category. -/
theorem canonicalAlgebra_drinfeldDimension
    (s : ∀ i : SimpleClass B, i.rep ≅ (doubleDual B).obj i.rep) :
    quantumDimension k (drinfeldIso (canonicalAlgebra k B).X).hom = categoricalDimOfIso k s := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
  let := Fintype.ofFinite (SimpleClass B)
  rw [drinfeldDimension_underlying]
  exact induction_unit_drinfeld_dimension k s

end

variable (B : Type*) [Category* B] [FusionCategory ℂ B]

/-- A positive ribbon on `Z(B)` forces the intrinsic identity
`dim(B) = FPdim(B)` for *every* choice of double-dual identifications. -/
theorem categoricalDim_of_positive_center
    (s : ∀ i : SimpleClass B, i.rep ≅ (doubleDual B).obj i.rep) :
    letI := FusionCategory.center ℂ B
    letI := BraidedFusionCategory.ofExisting ℂ (Center B)
    ∀ {r : RibbonStructure (Center B)}, PositiveRibbon r →
      categoricalDimOfIso ℂ s = (fusionGlobalFPDim (C := B) ℂ : ℂ) := by
  let := FusionCategory.center ℂ B
  let := BraidedFusionCategory.ofExisting ℂ (Center B)
  intro r h
  let L := (canonicalAlgebra ℂ B).X
  have tw : r.θ.hom.app L = 𝟙 L := h.twist_eq_id (canonicalAlgebra_lagrangian ℂ B).1
  have d := h.dimension_eq_fpDim L
  change quantumDimension ℂ (𝟙 L ≫ r.θ.hom.app L ≫ (drinfeldIso L).hom) = _ at d
  rw [tw, Category.id_comp, Category.id_comp, ← fpDim_center_underlying] at d
  rw [← canonicalAlgebra_drinfeldDimension, ← canonicalAlgebra_underlyingFPDim ℂ B]
  exact d

/-- A complex fusion category `B` is pseudo-unitary if and only if its
Drinfeld center `Z(B)` is pseudo-unitary. -/
theorem pseudoUnitary_center_iff :
    letI := FusionCategory.center ℂ B
    IsPseudoUnitary (Center B) ↔ IsPseudoUnitary B := by
  let := FusionCategory.center ℂ B
  let := BraidedFusionCategory.ofExisting ℂ (Center B)
  rw [pseudoUnitary_iff_positiveRibbon]
  constructor
  · rintro ⟨r,h⟩
    let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := B)
    let := Fintype.ofFinite (SimpleClass B)
    let s := simpleDoubleDualIso (C := B) ℂ
    exact ⟨s,categoricalDim_of_positive_center B s h⟩
  · intro h
    let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := Center B)
    let := Fintype.ofFinite (SimpleClass (Center B))
    obtain ⟨r,hr,_⟩ := exists_positive_center_ribbon h
    exact ⟨r,hr⟩

/-- Every positive ribbon on a Drinfeld center has multiplicative central
charge `1`, without a pseudo-unitarity or pivotal hypothesis on the base. -/
theorem positive_center_charge [Fintype (SimpleClass (Center B))] :
    letI := FusionCategory.center ℂ B
    letI := BraidedFusionCategory.ofExisting ℂ (Center B)
    ∀ {r : RibbonStructure (Center B)}, PositiveRibbon r → multiplicativeCentralCharge r = 1 := by
  let := FusionCategory.center ℂ B
  let := BraidedFusionCategory.ofExisting ℂ (Center B)
  intro r h
  have pu := (pseudoUnitary_center_iff B).mp (pseudoUnitary_iff_positiveRibbon.mpr ⟨r,h⟩)
  obtain ⟨t,ht,one⟩ := exists_positive_center_ribbon pu
  exact (h.charge_eq ht .refl).trans one

end CatLib.FusionCenter
