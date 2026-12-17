/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:37:04 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FrameSpecialization
public import CatLib.FusionCategory.Finiteness.AlgebraicPentagon
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Normalizing the unit of a multifusion category

Choose an algebraic isomorphism from the square of the unit to the unit,
and adjust the unit comparison so that it is the common unitor at the unit.
The triangle, together with faithfulness of tensoring by the unit, then
forces all unitors to be algebraic.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.TensorGauge
open CategoryTheory MonoidalCategory Semisimple AlgebraicFrame
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] (g : TensorGauge C)
    (ε : 𝟙_ C ≅ 𝟙_ C)

/-- The left unitor after change of tensor and unit comparisons. -/
def left (X : C) : (𝟙_ C) ⊗ X ≅ X :=
  TensorComparison.leftUnitor (𝟭 C) ε g.comparison X

/-- The right unitor after change of tensor and unit comparisons. -/
def right (X : C) : X ⊗ (𝟙_ C) ≅ X :=
  TensorComparison.rightUnitor (𝟭 C) ε g.comparison X

theorem triangle (X Y : C) :
    (g.associator X (𝟙_ C) Y).hom ≫ X ◁ (g.left ε Y).hom = (g.right ε X).hom ▷ Y :=
  TensorComparison.triangle (𝟭 C) ε g.comparison X Y

theorem unitors (v : (𝟙_ C) ⊗ (𝟙_ C) ≅ 𝟙_ C) :
    ∃ u : 𝟙_ C ≅ 𝟙_ C, (g.left u (𝟙_ C)).hom = v.hom ∧ (g.right u (𝟙_ C)).hom = v.hom := by
  let u := v.symm ≪≫ (g.component (𝟙_ C) (𝟙_ C)).symm ≪≫ λ_ (𝟙_ C)
  have h : (g.left u (𝟙_ C)).hom = v.hom := by
    change (𝟭 C).map (g.left u (𝟙_ C)).hom = _
    simp only [left, TensorComparison.leftUnitor, Functor.preimageIso_hom,
      Functor.map_preimage, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id]
    change (g.component (𝟙_ C) (𝟙_ C)).inv ≫ u.inv ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = v.hom
    rw [unitors_equal, rightUnitor_naturality, ← unitors_equal]
    simp [u]
  exact ⟨u, h, (@unitors_equal C _ (g.transported u)).symm.trans h⟩

end CatLib.DavydovYetter.TensorGauge

namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Semisimple AlgebraicFrame
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [MultifusionCategory k C] (D : TensorFrames k C)
    (H : AlgebraicFrame k (𝟙_ C))

/-- An algebraic associator admits a compatible algebraic choice of unitors
for any given frame of the tensor unit. -/
theorem exists_algebraic_unitors {g : TensorGauge C} (h : AlgebraicTriple D g.cochain) :
    ∃ u : 𝟙_ C ≅ 𝟙_ C, ∀ {X : C} (A : AlgebraicFrame k X),
      (H.tensor D A).Defined A (g.left u X).hom ∧ (A.tensor D H).Defined A (g.right u X).hom := by
  obtain ⟨v,hv⟩ := exists_defined_iso (H.tensor D H) H (λ_ (𝟙_ C))
  obtain ⟨u,hl,hr⟩ := g.unitors v
  refine ⟨u, ?_⟩
  intro X A
  constructor
  · apply defined_of_injective ((tensorLeft (𝟙_ C)).mapLinearMap k)
      (D := H.tensor D (H.tensor D A)) (E := H.tensor D A)
    · intro f t e
      change (𝟙_ C) ◁ f = (𝟙_ C) ◁ t at e
      exact (cancel_epi (λ_ _).hom).mp (by rw [← leftUnitor_naturality, e, leftUnitor_naturality])
    · intro f hf
      change (H.tensor D (H.tensor D A)).Defined (H.tensor D A) ((𝟙_ C) ◁ f)
      rw [← id_tensorHom]
      exact H.defined_id.tensor D hf
    · have hα : ((H.tensor D H).tensor D A).Defined (H.tensor D (H.tensor D A))
          (g.associator (𝟙_ C) (𝟙_ C) X).hom := h H H A
      have eq := (Iso.eq_inv_comp _).mpr (g.triangle u (𝟙_ C) X)
      change (H.tensor D (H.tensor D A)).Defined (H.tensor D A) ((𝟙_ C) ◁ (g.left u X).hom)
      rw [eq, hr, ← tensorHom_id]
      exact hα.inv.comp (hv.tensor D A.defined_id)
  · apply defined_of_injective ((tensorRight (𝟙_ C)).mapLinearMap k)
      (D := (A.tensor D H).tensor D H) (E := A.tensor D H)
    · intro f t e
      change f ▷ (𝟙_ C) = t ▷ (𝟙_ C) at e
      exact (cancel_epi (ρ_ _).hom).mp (by rw [← rightUnitor_naturality, e, rightUnitor_naturality])
    · intro f hf
      change ((A.tensor D H).tensor D H).Defined (A.tensor D H) (f ▷ (𝟙_ C))
      rw [← tensorHom_id]
      exact hf.tensor D H.defined_id
    · change ((A.tensor D H).tensor D H).Defined (A.tensor D H) ((g.right u X).hom ▷ (𝟙_ C))
      rw [← g.triangle, hl, ← id_tensorHom]
      exact (h A H H).comp (A.defined_id.tensor D hv)

end CatLib.DavydovYetter
