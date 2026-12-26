/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:21:05 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.Compatible
public import CatLib.TensorCategory.Basic

/-! # Existence of tensor structures on given linear monoidal categories

These propositions let us assert the usual CatLib axioms without first choosing
duals or a compatible abelian structure. They are useful for transport, where
the morphism modules and tensor are fixed. Given any choice of duals, use
`withDuals` to recover the corresponding bundled structure on the same category.
The construction is explicit, so it never overrides ambient instances.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
universe w v u

/-- The ambient hypotheses needed to state the tensor category axioms. -/
structure TensorSupport (C : Type u) [Category.{v} C] [p : Preadditive C]
    [MonoidalCategory C] : Prop where
  abelian : ∃ a : Abelian C, a.toPreadditive = p
  rigid : Nonempty (RigidCategory C)
  additive : MonoidalPreadditive C

/-- The given operations admit a multitensor structure, independently of dual choices. -/
class AdmitsMultitensor (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [p : Preadditive C] [Linear k C] [MonoidalCategory C] : Prop extends TensorSupport C where
  laws : letI := abelianOfPreadditive p abelian
         letI := additive
         ∀ [RigidCategory C], IsMultitensorCategory k C

/-- The given operations admit a tensor structure, independently of dual choices. -/
class AdmitsTensor (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [p : Preadditive C] [Linear k C] [MonoidalCategory C] : Prop extends TensorSupport C where
  laws : letI := abelianOfPreadditive p abelian
         letI := additive
         ∀ [RigidCategory C], IsTensorCategory k C

/-- The given operations admit a multifusion structure, independently of dual choices. -/
class AdmitsMultifusion (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [p : Preadditive C] [Linear k C] [MonoidalCategory C] : Prop extends TensorSupport C where
  laws : letI := abelianOfPreadditive p abelian
         letI := additive
         ∀ [RigidCategory C], IsMultifusionCategory k C

/-- The given operations admit a fusion structure, independently of dual choices. -/
class AdmitsFusion (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [p : Preadditive C] [Linear k C] [MonoidalCategory C] : Prop extends TensorSupport C where
  laws : letI := abelianOfPreadditive p abelian
         letI := additive
         ∀ [RigidCategory C], IsFusionCategory k C

section Existing
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]

theorem AdmitsMultitensor.ofExisting [h : IsMultitensorCategory k C] : AdmitsMultitensor k C where
  abelian := ⟨inferInstance, rfl⟩
  rigid := ⟨inferInstance⟩
  additive := inferInstance
  laws := by
    intro r
    exact { h.toLocallyFinite, h.toMonoidalLinear with }

theorem AdmitsTensor.ofExisting [h : IsTensorCategory k C] : AdmitsTensor k C where
  abelian := ⟨inferInstance, rfl⟩
  rigid := ⟨inferInstance⟩
  additive := inferInstance
  laws := by
    intro r
    exact { h.toLocallyFinite, h.toMonoidalLinear with unit_scalars := h.unit_scalars }

theorem AdmitsMultifusion.ofExisting [h : IsMultifusionCategory k C] : AdmitsMultifusion k C where
  abelian := ⟨inferInstance, rfl⟩
  rigid := ⟨inferInstance⟩
  additive := inferInstance
  laws := by
    intro r
    exact { h.toLocallyFinite, h.toMonoidalLinear with
      semisimple := h.semisimple, exists_cover := h.exists_cover,
      presentation := h.presentation, finite_simples := h.finite_simples }

theorem AdmitsFusion.ofExisting [h : IsFusionCategory k C] : AdmitsFusion k C where
  abelian := ⟨inferInstance, rfl⟩
  rigid := ⟨inferInstance⟩
  additive := inferInstance
  laws := by
    intro r
    exact { h.toLocallyFinite, h.toMonoidalLinear with
      semisimple := h.semisimple, exists_cover := h.exists_cover,
      presentation := h.presentation, finite_simples := h.finite_simples, unit_scalars := h.unit_scalars }

end Existing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [p : Preadditive C] [Linear k C] [MonoidalCategory C]

instance AdmitsMultitensor.toAdmitsLocallyFinite [h : AdmitsMultitensor k C] :
    AdmitsLocallyFinite k C :=
  ⟨h.abelian, (@h.laws h.rigid.some).toLocallyFinite⟩

instance AdmitsTensor.toAdmitsMultitensor [h : AdmitsTensor k C] : AdmitsMultitensor k C :=
  ⟨h.toTensorSupport, fun [r : RigidCategory C] => (@h.laws r).toIsMultitensorCategory⟩

instance AdmitsMultifusion.toAdmitsMultitensor [h : AdmitsMultifusion k C] :
    AdmitsMultitensor k C :=
  ⟨h.toTensorSupport, fun [r : RigidCategory C] => (@h.laws r).toIsMultitensorCategory⟩

instance AdmitsMultifusion.toAdmitsFiniteAbelian [h : AdmitsMultifusion k C] :
    AdmitsFiniteAbelian k C :=
  letI := abelianOfPreadditive p h.abelian
  letI := h.additive
  letI := h.rigid.some
  letI := @h.laws ‹RigidCategory C›
  AdmitsFiniteAbelian.ofExisting k

theorem AdmitsMultifusion.toHasSimpleBiproducts (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [p : Preadditive C] [Linear k C] [MonoidalCategory C]
    [h : AdmitsMultifusion k C] :
    HasSimpleBiproducts C := by
  let := abelianOfPreadditive p h.abelian
  exact ⟨fun X => (hasSimpleBiproduct_iff X).mpr ((@h.laws h.rigid.some).semisimple X)⟩

instance AdmitsFusion.toAdmitsTensor [h : AdmitsFusion k C] : AdmitsTensor k C :=
  letI := abelianOfPreadditive p h.abelian
  letI := h.additive
  ⟨h.toTensorSupport, fun [r : RigidCategory C] => (@h.laws r).toIsTensorCategory⟩

instance AdmitsFusion.toAdmitsMultifusion [h : AdmitsFusion k C] : AdmitsMultifusion k C :=
  ⟨h.toTensorSupport, fun [r : RigidCategory C] => (@h.laws r).toIsMultifusionCategory⟩

theorem AdmitsMultitensor.hasDuals [h : AdmitsMultitensor k C] : Nonempty (RigidCategory C) :=
  h.toTensorSupport.rigid

theorem AdmitsMultitensor.monoidalPreadditive (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [h : AdmitsMultitensor k C] :
    MonoidalPreadditive C := h.toTensorSupport.additive

theorem AdmitsMultitensor.monoidalLinear [h : AdmitsMultitensor k C] :
    @MonoidalLinear k _ C _ _ _ _ (AdmitsMultitensor.monoidalPreadditive k) :=
  (@h.laws h.rigid.some).toMonoidalLinear

theorem AdmitsTensor.unit_scalars [h : AdmitsTensor k C] :
    Function.Bijective (algebraMap k (End (𝟙_ C))) :=
  (@h.laws h.rigid.some).unit_scalars

section
variable (k C)

/-- Supply a multitensor structure with the requested duals. -/
abbrev AdmitsMultitensor.withDuals [r : RigidCategory C] [h : AdmitsMultitensor k C] :
    MultitensorCategory k C :=
  letI := abelianOfPreadditive p h.abelian
  letI := h.toTensorSupport.additive
  letI := @h.laws r
  MultitensorCategory.ofExisting k C

/-- Supply a tensor structure with the requested duals. -/
abbrev AdmitsTensor.withDuals [r : RigidCategory C] [h : AdmitsTensor k C] :
    TensorCategory k C :=
  letI := abelianOfPreadditive p h.abelian
  letI := h.toTensorSupport.additive
  letI := @h.laws r
  TensorCategory.ofExisting k C

/-- Supply a multifusion structure with the requested duals. -/
abbrev AdmitsMultifusion.withDuals [r : RigidCategory C] [h : AdmitsMultifusion k C] :
    MultifusionCategory k C :=
  letI := abelianOfPreadditive p h.abelian
  letI := h.toTensorSupport.additive
  letI := @h.laws r
  MultifusionCategory.ofExisting k C

/-- Supply a fusion structure with the requested duals. -/
abbrev AdmitsFusion.withDuals [r : RigidCategory C] [h : AdmitsFusion k C] :
    FusionCategory k C :=
  letI := abelianOfPreadditive p h.abelian
  letI := h.toTensorSupport.additive
  letI := @h.laws r
  FusionCategory.ofExisting k C

/-- A rigid structure on a multitensor category, chosen among those that exist. -/
@[reducible]
noncomputable def AdmitsMultitensor.rigidCategory [h : AdmitsMultitensor k C] : RigidCategory C :=
  Classical.choice h.rigid

variable {C}

/-- Every object of a multitensor category has a right dual. -/
theorem AdmitsMultitensor.exists_rightDual [h : AdmitsMultitensor k C] (X : C) :
    ∃ Y : C, Nonempty (ExactPairing X Y) := by
  obtain ⟨r⟩ := h.rigid
  exact ⟨Xᘁ, ⟨inferInstance⟩⟩

/-- Every object of a multitensor category has a left dual. -/
theorem AdmitsMultitensor.exists_leftDual [h : AdmitsMultitensor k C] (X : C) :
    ∃ Y : C, Nonempty (ExactPairing Y X) := by
  obtain ⟨r⟩ := h.rigid
  exact ⟨ᘁX, ⟨inferInstance⟩⟩

end
end CatLib
