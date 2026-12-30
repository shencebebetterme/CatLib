/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:50:19 +08:00
-/
module

public import CatLib.Modular.DatumSymmetries
public import CatLib.Modular.MarkingConditions

/-! # The fibre over a ribbon structure

Matrix symmetries act on the categorifications of the same abstract
datum in one braided category. The action is free and two markings have
the same ribbon structure exactly when they lie in the same orbit.
This describes all possible labels before quotienting by equivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum.Categorification
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] {D : ModularDatum k I}
    {C : Type*} [Category* C] [BraidedFusionCategory k C] (Q : D.Categorification C)

/-- Precompose the labels by a matrix symmetry. Both the category
and the ribbon are unchanged. -/
def relabel (σ : D.symmetries) : D.Categorification C where
  ringEquiv := (D.symmetryOnRows σ).trans Q.ringEquiv
  indices := σ.val.trans Q.indices
  on_basis i := by rw [RingEquiv.trans_apply, symmetryOnRows_basis, Q.on_basis]; rfl
  ribbon := Q.ribbon
  modular := Q.modular
  sMatrix_eq i j := (Q.sMatrix_eq _ _).trans (σ.property.2.1 i j)
  twist_eq i := by
    rw [Equiv.trans_apply, Q.twist_eq, σ.property.2.2 i]

variable [IsAlgClosed k]

instance : MulAction D.symmetries (D.Categorification C) where
  smul σ Q := Q.relabel σ⁻¹
  one_smul _ := ext_indices rfl
  mul_smul _ _ _ := ext_indices rfl

@[simp] theorem smul_indices (σ : D.symmetries) (i : I) :
    (σ • Q).indices i = Q.indices (σ.val.symm i) := rfl

@[simp] theorem smul_ribbon (σ : D.symmetries) :
    (σ • Q).ribbon = Q.ribbon := rfl

theorem smul_injective : Function.Injective (fun σ : D.symmetries => σ • Q) := by
  intro σ δ h
  apply Subtype.ext
  apply Equiv.symm_bijective.injective
  ext i
  exact Q.indices.injective (congrArg (fun R : D.Categorification C => R.indices i) h)

/-- Between any two choices of labels for the same ribbon there is a
unique relabelling. -/
theorem sameRibbon_iff (R : D.Categorification C) :
    Q.ribbon = R.ribbon ↔ ∃! σ : D.symmetries, σ • Q = R := by
  refine ⟨fun hr => ?_, fun ⟨σ, h, _⟩ => (Q.smul_ribbon σ).symm.trans (congrArg ribbon h)⟩
  let p := Q.indices.trans R.indices.symm
  have hp (i : I) : R.indices (p i) = Q.indices i := R.indices.apply_symm_apply _
  have mem : p ∈ D.symmetries := by
    refine ⟨R.indices.injective ?_, fun i j => ?_, fun i => ?_⟩
    · rw [hp, ModularDimension.vacuum_label Q, ModularDimension.vacuum_label R]
    · rw [← R.sMatrix_eq, hp, hp, ← hr, Q.sMatrix_eq]
    · apply inv_injective
      apply Units.ext
      rw [← R.twistScalar_eq, hp, ← hr, Q.twistScalar_eq]
  let σ : D.symmetries := ⟨p,mem⟩
  have he : σ • Q = R := by
    apply ext_indices
    ext i
    change Q.indices (Q.indices.symm (R.indices i)) = R.indices i
    exact Q.indices.apply_symm_apply _
  exact ⟨σ, he, fun δ hd => Q.smul_injective (hd.trans he.symm)⟩

/-- After choosing one realization, the other markings of this ribbon
are parametrized by the matrix symmetry group. -/
def ribbonFiberEquiv : D.symmetries ≃
    {R : D.Categorification C // R.ribbon = Q.ribbon} :=
  Equiv.ofBijective (fun σ => ⟨σ • Q, Q.smul_ribbon σ⟩) (by
    refine ⟨fun σ δ eq => Q.smul_injective (congrArg Subtype.val eq), ?_⟩
    rintro ⟨R, h⟩
    obtain ⟨σ,hs,_⟩ := (Q.sameRibbon_iff R).mp h.symm
    exact ⟨σ, Subtype.ext hs⟩)

end CatLib.ModularDatum.Categorification
