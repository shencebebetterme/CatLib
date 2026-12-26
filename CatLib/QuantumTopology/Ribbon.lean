/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:23:44 +08:00
-/
module

public import CatLib.QuantumTopology.Fusion
public import CatLib.Modular.DataEquiv
public import CatLib.TensorCategory.Ribbon.MonodromyTrace
public import Canon.Lemmas.TensorCat.TwistScalar
public import Canon.TensorCat.GaussSum
public import Canon.TensorCat.ModularTensorCategory
public import Canon.TensorCat.SameModularData
public import Canon.TensorCat.Functor

/-! # Ribbon traces and unnormalized modular data across the two conventions

The comparison works with arbitrary choices of representatives of simple
classes. It does not require a strict category, a pivotal normalization of S,
or preservation of a chosen list of objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory Limits MonoidalCategory FusionCenter BraidedFusionTrace
open scoped Classical

section Braided

variable (k : Type*) [Field k] (C D : Type*) [Category* C] [Category* D] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D]

theorem braided_iff : TensorCat.IsBraidedEquivalent k C D ↔
    Nonempty (LinearBraidedEquivalence k C D) := by
  constructor
  · rintro ⟨F, b, ⟨a, l, _, _, _⟩, e⟩
    exact ⟨{ equiv := F.asEquivalence, braided := b, additive := a, linear := l }⟩
  · rintro ⟨E⟩
    exact ⟨E.equiv.functor, E.braided, ⟨E.additive, E.linear, inferInstance,
      inferInstance, inferInstance⟩, inferInstance⟩

end Braided

section Ribbon
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

def ribbon (θ : 𝟭 C ≅ 𝟭 C) (h : TensorCat.IsRibbon θ) : RibbonStructure C where
  θ := θ
  tensor X Y := (h.1 X Y).trans (Category.assoc _ _ _).symm
  ribbon := h.2

theorem isRibbon (r : RibbonStructure C) : TensorCat.IsRibbon r.θ :=
  ⟨fun X Y => (r.tensor X Y).trans (Category.assoc _ _ _), r.ribbon⟩

theorem trace (r : RibbonStructure C) {X : C} (f : X ⟶ X) :
    TensorCat.ribbonTrace r.θ f = (r.trace f).asHom := by
  rw [RibbonStructure.trace, drinfeldIso_hom]
  rfl
end Ribbon

section Data
variable (k : Type*) [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  (r : RibbonStructure C)

theorem endScalar (f : End (𝟙_ C)) :
    TensorCat.endScalar k f.asHom = (TensorCategory.unitEndEquiv C k).symm f := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let a := (TensorCategory.unitEndEquiv C k).symm f
  have e : algebraMap k (End (𝟙_ C)) a = f :=
    (TensorCategory.unitEndEquiv C k).apply_symm_apply f
  rw [Algebra.algebraMap_eq_smul_one] at e
  exact (congrArg (TensorCat.endScalar k) (congrArg End.asHom e).symm).trans
    (TensorCat.endScalar_smul_id k (id_nonzero _) a)

theorem dimension (i : SimpleClass C) :
    TensorCat.ribbonScalarDim k r.θ ((labels C) i).out = ribbonSimpleDimensionOver k r i := by
  rw [TensorCat.ribbonScalarDim, TensorCat.ribbonDim, trace, endScalar,
    ← ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  have h := r.trace_conjugate (labelIso C i) (𝟙 _)
  rw [Category.id_comp, Iso.inv_hom_id] at h
  exact congrArg (TensorCategory.unitEndEquiv C k).symm h.symm

theorem entry (i j : SimpleClass C) :
    TensorCat.sMatrix k r.θ (labels C i) (labels C j) = r.sMatrix k i j := by
  unfold TensorCat.sMatrix TensorCat.sPairing
  rw [trace, endScalar]
  exact congrArg (TensorCategory.unitEndEquiv C k).symm
    (r.trace_doubleBraiding_iso (labelIso C i) (labelIso C j))

theorem modular_iff :
    TensorCat.IsModularTensorCategory k r.θ ↔ r.IsModular k := by
  let := SimpleClass.fintype k C
  have eq : r.sMatrix k = (TensorCat.sMatrix k r.θ).submatrix (labels C) (labels C) :=
    Matrix.ext fun i j => (entry k r i j).symm
  constructor
  · rintro ⟨_, ft, h⟩
    change (r.sMatrix k).det ≠ 0
    rw [eq, Matrix.det_submatrix_equiv_self]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero
  · intro h
    let := Fintype.ofEquiv _ (labels C)
    refine ⟨⟨isFusion k C, isRibbon r⟩, inferInstance, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
    rw [← Matrix.det_submatrix_equiv_self (labels C), ← eq]
    exact isUnit_iff_ne_zero.mpr h

theorem twist [IsAlgClosed k] (i : SimpleClass C) :
    TensorCat.twistScalar k r.θ (labels C i).out = twistScalar k r i := by
  rw [TensorCat.twistScalar_eq_of_iso k r.θ (labelIso C i), TensorCat.twistScalar,
    ← twistScalar_smul_id k r i]
  exact TensorCat.endScalar_smul_id k (id_nonzero i.rep) _

end Data

variable {C D : Type*} [Category* C] [Category* D] [BraidedFusionCategory ℂ C]
  [BraidedFusionCategory ℂ D] {r : RibbonStructure C} {s : RibbonStructure D}

theorem positive_iff (r : RibbonStructure C) :
    TensorCat.IsPositiveTwist (RingHom.id ℂ) r.θ ↔ PositiveRibbon r := by
  rw [positiveRibbon_iff]
  constructor
  · intro h i
    obtain ⟨x, hx, e⟩ := h.2 (labels C i)
    rw [RingHom.id_apply, dimension] at e
    exact ⟨x, hx, e⟩
  · intro h
    refine ⟨⟨isFusion ℂ C, isRibbon r⟩, ?_⟩
    intro a
    obtain ⟨i, rfl⟩ := (labels C).surjective a
    rw [RingHom.id_apply, dimension]
    exact h i

theorem sameData (hr : PositiveRibbon r) (hs : PositiveRibbon s) (hm : s.IsModular ℂ)
    (h : TensorCat.HaveSameModularData ℂ r.θ s.θ) : Nonempty (ModularDataEquiv ℂ r s) := by
  obtain ⟨_, _, f, a, b⟩ := h
  let e := ((labels C).trans f).trans (labels D).symm
  have he (i) : labels D (e i) = f (labels C i) := (labels D).apply_symm_apply _
  refine ⟨ModularDataEquiv.ofPositive hr hs hm e ?_ ?_⟩
  · intro i j
    rw [← entry, ← entry, he, he, a]
  · intro i
    rw [← twist, ← twist, he, b]

end CatLib.QuantumTopology
