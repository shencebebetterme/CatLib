/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:57:22 +08:00
-/
module

public import CatLib.Modular.CentralCharge
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic
public import CatLib.Modular.ReverseRibbonData
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.FusionCategory.EssentialImage
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.TensorCategory.Unitary.PseudoUnitary
public import CatLib.TensorCategory.GaussSum
import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps

/-! # Detecting the positive ribbon twist by a closed crossing

For a simple object `X`, the scalar of the untwisted closure of `c(X,Xᘁ)`
times `θ_X` is the ribbon dimension. Positivity fixes this dimension to
`FPdim(X)`. Thus a fully faithful braided tensor functor preserves the positive
twist, and an embedding with reversed braiding inverts it.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal FusionCenter
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D]

/-- The closed crossing for a chosen right dual pair. -/
def crossingClosure (X Y : C) [ExactPairing X Y] : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y

/-- A strong braided tensor functor sends a closed crossing to the corresponding
closed crossing for the transported pairing. -/
theorem crossingClosure_map (F : C ⥤ D) [F.Braided] (X Y : C) [ExactPairing X Y] :
    letI := mapExactPairing F X Y
    crossingClosure (F.obj X) (F.obj Y) = ε F ≫ F.map (crossingClosure X Y) ≫ η F := by
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫
    (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X ≫ F.map (ε_ X Y) ≫ η F = _
  rw [← Functor.LaxBraided.braided_assoc]
  simp only [crossingClosure, Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.map_comp]

end

namespace FusionCenter

section Scalar
variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (r : RibbonStructure C)

/-- Scalar twist equations transport through isomorphisms. -/
theorem scalarTwist_iso {X Y : C} (e : X ≅ Y) {a : k}
    (hy : r.θ.hom.app Y = a • 𝟙 Y) : r.θ.hom.app X = a • 𝟙 X := by
  apply (cancel_mono e.hom).mp
  erw [← show e.hom ≫ r.θ.hom.app Y = r.θ.hom.app X ≫ e.hom from r.θ.hom.naturality e.hom,
    hy, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The twist on a tensor product with trivial monodromy. -/
theorem scalarTwist_tensor {X Y : C} (c : Centralizes X Y) {a b : k}
    (hx : r.θ.hom.app X = a • 𝟙 X) (hy : r.θ.hom.app Y = b • 𝟙 Y) :
    r.θ.hom.app (X ⊗ Y) = (a * b) • 𝟙 _ := by
  rw [r.tensor, show (doubleBraiding X Y).hom = 𝟙 _ from c, Category.id_comp, hx, hy]
  simp [MonoidalCategory.tensorHom_def, Linear.comp_smul, smul_smul, mul_comm]

theorem twistScalar_of_iso [IsAlgClosed k] (i : SimpleClass C) {Y : C}
    (e : i.rep ≅ Y) {a : k} (hy : r.θ.hom.app Y = a • 𝟙 Y) :
    twistScalar k r i = a :=
  smul_left_injective k (id_nonzero i.rep)
    ((twistScalar_smul_id k r i).trans (scalarTwist_iso r e hy))

end Scalar


variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
    [BraidedFusionCategory ℂ D] (r : RibbonStructure C)

/-- Positive ribbon dimensions agree with Perron dimensions on all simples. -/
def PositiveRibbon : Prop :=
  ∀ i : SimpleClass C, ribbonSimpleDimension r i = (fusionFPDim ℂ i.rep : ℂ)

/-- It suffices to test positivity, without computing Perron dimensions. -/
theorem positiveRibbon_iff : PositiveRibbon r ↔
    ∀ i : SimpleClass C, ∃ a : ℝ, 0 < a ∧ ribbonSimpleDimension r i = (a : ℂ) := by
  constructor
  · exact fun h i => ⟨_, fusionFPDim_rep_pos ℂ i, h i⟩
  · exact fun h => PivotalStructure.dimension_eq_fpDim_of_positive r.toBraidingTwist.toPivotal h

/-- The unbundled positivity test agrees with the FP dimension condition
for a ribbon structure. -/
theorem isPositiveTwist_iff_positiveRibbon :
    TensorCategory.IsPositiveTwist (RingHom.id ℂ) r.θ ↔ PositiveRibbon r := by
  rw [TensorCategory.IsPositiveTwist, and_iff_right (r.premodular ℂ), positiveRibbon_iff]
  simp only [RingHom.id_apply, ribbonScalarDim_rep, ribbonSimpleDimension]

/-- The ribbon dimension at a simple scalar twist is `θ_X` times the closed crossing.
This also holds for a pairing different from the chosen rigid structure. -/
theorem scalar_twist_closure (X Y : C) [p : ExactPairing X Y] {a : ℂ}
    (e : r.θ.hom.app X = a • 𝟙 X) :
    a • crossingClosure X Y = ribbonTrace ℂ r X (𝟙 X) • 𝟙 (𝟙_ C) := by
  have eq := (TensorCategory.unitEndEquiv C ℂ).apply_symm_apply (r.trace (𝟙 X))
  change algebraMap ℂ (End (𝟙_ C)) (ribbonTrace ℂ r X (𝟙 X)) = r.trace (𝟙 X) at eq
  rw [Algebra.algebraMap_eq_smul_one] at eq
  have h := (congrArg End.asHom eq).trans (r.trace_eq_closure_of_pairing p (𝟙 X))
  rw [e, Category.id_comp, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul] at h
  exact h.symm

theorem PositiveRibbon.dimension {r : RibbonStructure C} (h : PositiveRibbon r)
    (X : C) [Simple X] : ribbonTrace ℂ r X (𝟙 X) = (fusionFPDim ℂ X : ℂ) := by
  let i := SimpleClass.of X
  obtain ⟨e⟩ : Nonempty (X ≅ i.rep) := SimpleClass.of_eq_iff.mp i.of_rep.symm
  rw [fusionFPDim_iso ℂ e, ← h i, ribbonTrace_id_eq_pivotalDimension]
  exact congrArg (TensorCategory.unitEndEquiv C ℂ).symm
    (pivotalDimension_iso r.toBraidingTwist.toPivotal e)

/-- Characterization of the positive twist by the equation
`a • closure(X,Y) = FPdim(X) • 𝟙`. -/
theorem PositiveRibbon.twist_of_closure {r : RibbonStructure C} (h : PositiveRibbon r)
    (X Y : C) [Simple X] [ExactPairing X Y] {a : ℂ}
    (cl : a • crossingClosure X Y = (fusionFPDim ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    r.θ.hom.app X = a • 𝟙 X := by
  obtain ⟨b,hb⟩ := (split_of_isAlgClosed C ℂ X).2 (End.of (r.θ.hom.app X))
  have eq : r.θ.hom.app X = b • 𝟙 X := by
    simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom hb).symm
  have d := scalar_twist_closure r X Y eq
  rw [h.dimension X] at d
  have nz : crossingClosure X Y ≠ 0 := by
    intro z
    rw [z,smul_zero] at cl
    have pos := fusionFPDim_pos_of_nonzero ℂ X (fun t => id_nonzero X (t.eq_of_tgt _ _))
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    exact smul_ne_zero (by exact_mod_cast pos.ne' : (fusionFPDim ℂ X : ℂ) ≠ 0)
      (id_nonzero (𝟙_ C)) cl.symm
  exact eq.trans (congrArg (· • 𝟙 X) (smul_left_injective ℂ nz (d.trans cl.symm)))

section Embedding
variable {r} {s : RibbonStructure D}

/-- A braided embedding preserves the unique scalar specified by a closed crossing
of a simple object. This statement requires a positive twist only in the target. -/
theorem PositiveRibbon.map_closed_crossing (hs : PositiveRibbon s)
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ] [F.Braided] (ff : F.FullyFaithful)
    (X Y : C) [Simple X] [ExactPairing X Y] {a : ℂ}
    (cl : a • crossingClosure X Y = (fusionFPDim ℂ X : ℂ) • 𝟙 (𝟙_ C)) :
    s.θ.hom.app (F.obj X) = a • 𝟙 (F.obj X) := by
  let := FusionImage.simple ℂ F ff X
  let := mapExactPairing F X Y
  apply hs.twist_of_closure _ (F.obj Y)
  rw [crossingClosure_map, fusionFPDim_map ℂ F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm, ← Linear.comp_smul, ← Linear.smul_comp, ← F.map_smul, cl,
    F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η]

/-- A fully faithful linear braided tensor functor preserves positive twists on simples. -/
theorem PositiveRibbon.map_twist (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ] [F.Braided] (ff : F.FullyFaithful) (i : SimpleClass C) :
    s.θ.hom.app (F.obj i.rep) = twistScalar ℂ r i • 𝟙 (F.obj i.rep) := by
  apply hs.map_closed_crossing F ff _ (i.repᘁ : C)
  rw [scalar_twist_closure r _ _ (twistScalar_smul_id ℂ r i).symm, hr.dimension]

/-- A fully faithful braided functor preserves a positive twist on every object. -/
theorem PositiveRibbon.map_app (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ] [F.Braided] (ff : F.FullyFaithful) (X : C) :
    F.map (r.θ.hom.app X) = s.θ.hom.app (F.obj X) := by
  have h : (Functor.whiskerRight r.θ.hom F : F ⟶ F) = Functor.whiskerLeft F s.θ.hom := by
    apply Semisimple.additive_natTrans_ext (IsMultifusionCategory.semisimple (k := ℂ)) F F
    intro i
    change F.map (r.θ.hom.app i.rep) = s.θ.hom.app (F.obj i.rep)
    rw [hr.map_twist hs F ff, ← twistScalar_smul_id ℂ r i, F.map_smul]
    exact congrArg (fun u => twistScalar ℂ r i • u) (F.map_id i.rep)
  exact NatTrans.congr_app h X

/-- Reversal preserves the chosen positive ribbon dimensions. -/
theorem PositiveRibbon.reverse (hr : PositiveRibbon r) :
    let t := r.reverse
    letI := reverseBraiding C
    letI := BraidedFusionCategory.ofExisting ℂ C
    PositiveRibbon t :=
  fun i => (reverseRibbon_dimension r i).trans (hr i)

/-- The inverse twist closes the opposite crossing to the same positive dimension. -/
theorem PositiveRibbon.reverse_closure (hr : PositiveRibbon r) (i : SimpleClass C) :
    let a := twistScalar ℂ r i
    letI := reverseBraiding C
    a⁻¹ • crossingClosure i.rep (i.repᘁ : C) =
      (fusionFPDim ℂ i.rep : ℂ) • 𝟙 (𝟙_ C) := by
  change (twistScalar ℂ r i)⁻¹ • (η_ i.rep (i.repᘁ : C) ≫
    (β_ (i.repᘁ : C) i.rep).inv ≫ ε_ i.rep (i.repᘁ : C)) = _
  have nz := (Vafa.twistUnit ℂ r i).ne_zero
  have hh := scalar_twist_closure r i.rep (i.repᘁ : C) (twistScalar_smul_id ℂ r i).symm
  rw [hr.dimension] at hh
  rw [reverseCrossing_evaluation r i, Linear.comp_smul, smul_smul, sq,
    inv_mul_cancel_left₀ (show twistScalar ℂ r i ≠ 0 from nz)]
  exact hh

end Embedding

end FusionCenter
end CatLib
