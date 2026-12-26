/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Muger
public import CatLib.TensorCategory.Center.Semisimple.Ribbon
public import CatLib.TensorCategory.Center.Semisimple.Induction.Trace

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # Braidings and twists of induced objects -/

open CategoryTheory MonoidalCategory ExactPairing Limits Module

namespace CatLib.FusionCategory.Center
open CategoryTheory.Center

attribute [local instance 10000] RightRigidCategory.rightDual

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalStructure C] {ι : Type w} [Fintype ι] {s : ι → C} {h : IsSplittingFamily k s} {u : ι}
  {e : s u ≅ 𝟙_ C} {δ : ι → k}

omit [RigidCategory C] [PivotalStructure C] in
/-- At the unit `unitSwap` is made of the unitors. -/
theorem unitSwap_unit (h : IsSplittingFamily k s) (e : s u ≅ 𝟙_ C) (X : C) :
    unitSwap h e X (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv := by
  rw [← cancel_epi (X ◁ e.hom), unitSwap_naturality, unitSwap_self, crossUnit]
  simp [← comp_whiskerRight]

omit [PivotalStructure C] in
/-- If every object has an induced object, a transparent object of the centre is a sum of units
whose embeddings are morphisms of the centre. -/
theorem exists_total_of_muegerCentre {ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)}
    (hI : ∀ X : C, ∃ Y i p, IsInduced h e ψ δ X Y i p)
    (W : Center C) (hW : mugerCenter (Center C) W) :
    (∀ v : 𝟙_ C ⟶ W.1, ∃ f : 𝟙_ (Center C) ⟶ W, f.f = v) ∧
      ∃ (n : ℕ) (a : Fin n → (W.1 ⟶ 𝟙_ C)) (v : Fin n → (𝟙_ C ⟶ W.1)),
        ∑ j, a j ≫ v j = 𝟙 W.1 := by
  have key : ∀ X : C, (W.2.β X).hom ≫ unitSwap h e X W.1 = 𝟙 _ := fun X => by
    obtain ⟨Y, i, p, H⟩ := hI X
    have hc : (W.2.β Y.1).hom ≫ (Y.2.β W.1).hom = 𝟙 _ :=
      congrArg (·.f) (show (β_ W Y).hom ≫ (β_ Y W).hom = 𝟙 _ from hW Y trivial)
    calc
      _ = W.1 ◁ i ≫ ((W.2.β Y.1).hom ≫ (Y.2.β W.1).hom) ≫ W.1 ◁ p := by
        rw [← H.braiding, Category.assoc, W.2.naturality_assoc]
      _ = _ := by rw [hc, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, H.incl_proj,
        MonoidalCategory.whiskerLeft_id]
  refine ⟨fun v => ⟨⟨v, fun U => ?_⟩, rfl⟩, _, fun b => h.proj W.1 u b ≫ e.hom,
    fun b => e.inv ≫ h.incl W.1 u b, ?_⟩
  · have hinv : unitSwap h e U W.1 ≫ (W.2.β U).hom = 𝟙 _ := by
      rw [← cancel_epi (W.2.β U).hom, reassoc_of% (key U), Category.comp_id]
    have : U ◁ v = (ρ_ U).hom ≫ (λ_ U).inv ≫ v ▷ U ≫ (W.2.β U).hom := by
      rw [← Category.comp_id (U ◁ v), ← hinv, reassoc_of% (unitSwap_naturality h e U v),
        unitSwap_unit]
      simp
    change v ▷ U ≫ (W.2.β U).hom = (λ_ U ≪≫ (ρ_ U).symm).hom ≫ U ◁ v
    rw [this]
    simp
  · have := key (𝟙_ C)
    rw [HalfBraiding.β_unit_hom] at this
    simp only [unitSwap, crossUnit, Preadditive.comp_sum] at this
    rw [← cancel_epi (ρ_ W.1).hom, ← cancel_mono (ρ_ W.1).inv]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.comp_id, Iso.hom_inv_id]
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [unitors_inv_equal]

variable [HasScalarEnd k (𝟙_ C)]

variable {X : C} {Y : Center C} {i : X ⟶ Y.1} {p : Y.1 ⟶ X}

end CatLib.FusionCategory.Center
