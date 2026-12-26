/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Pivotal.Linear
public import Canon.Lemmas.Pivotal.Twist
public import Canon.Lemmas.TensorCat.CentralizerFunctor
public import Canon.Lemmas.TensorCat.Equivalence.Simples
public import Canon.Lemmas.TensorCat.SVec
public import Canon.Lemmas.TensorCat.Unitary
public import Canon.ModularExtension.Basic

@[expose] public section
/-! # Modular extensions: first consequences -/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

section Transport

/-- A minimal extension followed by a braided, additive and linear equivalence is a minimal
extension. -/
theorem IsMinimalExtension.comp_equivalence
    {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M]
    {M' : Type u₃} [Category.{v₃} M'] [Preadditive M'] [Linear ℂ M'] [MonoidalCategory M']
    [BraidedCategory M']
    {ι : B ⥤ M} [ι.Braided] (h : IsMinimalExtension ι)
    (F : M ⥤ M') [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    IsMinimalExtension (ι ⋙ F) := by
  have := h.additive
  have := h.linear
  have := h.full
  have := h.faithful
  have hF : IsBraidedEquivalent ℂ M M' :=
    ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩
  have := h.isFusion
  refine
    { isFusion := hF.isTensorEquivalent.isFusion
      hasTrivialMugerCenter := hF.hasTrivialMugerCenter_iff.1 h.hasTrivialMugerCenter
      additive := inferInstance
      linear := inferInstance
      full := inferInstance
      faithful := inferInstance
      centralizer_map_mugerCenter := ?_ }
  ext Y
  constructor
  · intro hY
    have hX : centralizer ((mugerCenter B).map ι) (F.objPreimage Y) := by
      rintro W ⟨Z, hZ, ⟨i⟩⟩
      apply Centralize.of_map F
      exact (hY (F.obj W) ⟨Z, hZ, ⟨F.mapIso i⟩⟩).of_iso_left (F.objObjPreimageIso Y).symm
    rw [h.centralizer_map_mugerCenter] at hX
    obtain ⟨b, ⟨e⟩⟩ := hX
    exact ⟨b, ⟨F.mapIso e ≪≫ F.objObjPreimageIso Y⟩⟩
  · rintro ⟨b, ⟨e⟩⟩ W ⟨Z, hZ, ⟨i⟩⟩
    have hb : centralizer ((mugerCenter B).map ι) (ι.obj b) := by
      rw [h.centralizer_map_mugerCenter]
      exact ⟨b, ⟨Iso.refl _⟩⟩
    exact ((Centralize.map F (hb (ι.obj Z) ((mugerCenter B).prop_map_obj ι hZ))).of_iso_left
      e).of_iso_right i

end Transport

section SuperModular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- An object of a braided linear category isomorphic to one with self-braiding `-𝟙` has
self-braiding `-𝟙`. -/
theorem braiding_self_eq_neg_id_of_iso {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] {X Y : C} (e : X ≅ Y)
    (h : (β_ Y Y).hom = -𝟙 _) : (β_ X X).hom = -𝟙 _ := by
  have h1 : (β_ X X).hom = (e.hom ⊗ₘ e.hom) ≫ (β_ Y Y).hom ≫ (e.inv ⊗ₘ e.inv) := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, e.hom_inv_id,
      tensorHom_id, id_whiskerRight, Category.comp_id]
  rw [h1, h, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
    tensorHom_comp_tensorHom, e.hom_inv_id, tensorHom_id, id_whiskerRight]

end SuperModular

end TensorCat
