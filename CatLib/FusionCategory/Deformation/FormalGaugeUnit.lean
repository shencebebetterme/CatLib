/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 20:36:12 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FormalUnitors
public import CatLib.CategoryTheory.Monoidal.StrongUnit

/-! # Restoring the unit comparison of a formal gauge

Apply the uniqueness of strong unit comparisons to the identity functor on
the formal series category. Specialization at degree zero shows that its
unit comparison is the identity modulo the deformation parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory FormalSeries TensorReassociation
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- Both unitors of a formal monoidal structure, regarded as a unit for
its underlying associative tensor product. -/
def FormalMonoidal.constraints (x : FormalMonoidal C) :
    x.toFormalAssociator.reassociation.LR (𝟙_ (FormalSeries C)) where
  left := NatIso.ofComponents x.left (by
    intro X Y f
    change (𝟙 (𝟙_ _) ⊗ₘ f) ≫ (x.left Y).hom = (x.left X).hom ≫ f
    rw [id_tensorHom, x.left_natural])
  right := NatIso.ofComponents x.right (by
    intro X Y f
    change (f ⊗ₘ 𝟙 (𝟙_ _)) ≫ (x.right Y).hom = (x.right X).hom ≫ f
    rw [tensorHom_id, x.right_natural])
  triangle X Y := by
    simpa only [TensorReassociation.left, TensorReassociation.right,
      FormalAssociator.reassociation, id_tensorHom, tensorHom_id] using! x.triangle X Y

/-- The associator square is exactly the compatibility of a strong
multiplicative functor with reassociation. -/
def FormalAssociator.Gauge.comparison {x y : FormalAssociator C} (g : x.Gauge y) :
    x.reassociation.Comparison y.reassociation (𝟭 _) where
  μ X Y := (g.iso.app X).app Y
  natural f h := TwoCochain.natural_tensor (C := FormalSeries C) g.iso.hom f h
  assoc X Y Z := by
    simpa only [TensorReassociation.left, TensorReassociation.right,
      FormalAssociator.reassociation, id_tensorHom, tensorHom_id] using! g.intertwines X Y Z

namespace FormalMonoidal

variable {x y : FormalMonoidal C}

/-- For a fixed tensor comparison the unit comparison is forced. -/
theorem existsUnique_unit (g : x.toFormalAssociator.Gauge y.toFormalAssociator) :
    ∃! e : 𝟙_ (FormalSeries C) ≅ 𝟙_ (FormalSeries C),
      g.comparison.LRMap x.constraints y.constraints e :=
  g.comparison.unique_of_image x.constraints y.constraints
    (g.comparison.imageUnit x.constraints.toSaavedra y.constraints (Iso.refl _)) rfl

/-- A gauge for the associator extends to both unitors. The reduction
of its left equation determines its constant unit coefficient. -/
theorem gauge_iff :
    Nonempty (x.Gauge y) ↔ Nonempty (x.toFormalAssociator.Gauge y.toFormalAssociator) := by
  refine ⟨fun ⟨g⟩ => ⟨g.toGauge⟩, ?_⟩
  rintro ⟨g⟩
  obtain ⟨e, h, _⟩ := existsUnique_unit g
  have hl (X : FormalSeries C) : (y.left X).hom =
      e.hom ▷ X ≫ (g.iso.hom.app (𝟙_ _)).app X ≫ (x.left X).hom := by
    simpa only [TensorReassociation.right, FormalAssociator.reassociation,
      tensorHom_id] using! (h.left X).symm
  have hr (X : FormalSeries C) : (y.right X).hom =
      X ◁ e.hom ≫ (g.iso.hom.app X).app (𝟙_ _) ≫ (x.right X).hom := by
    simpa only [TensorReassociation.left, FormalAssociator.reassociation,
      id_tensorHom] using! (h.right X).symm
  refine ⟨⟨g, e, ?_, hl, hr⟩⟩
  have t := congrArg (fun f => coeff f 0) (hl (𝟙_ _))
  simp only [coeff_comp_zero, coeff_whiskerRight, x.left_zero, y.left_zero, g.reduces,
    obj_unit, unitors_equal] at t
  erw [Category.id_comp] at t
  apply (cancel_epi (ρ_ (𝟙_ C)).hom).mp
  rw [Category.comp_id, ← rightUnitor_naturality]
  exact t.symm

/-- Full formal rigidity follows from vanishing of the native third
Davydov–Yetter cohomology. -/
theorem rigidity_of_subsingleton_H3 (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]
    [Subsingleton (H3 C k)] (x : FormalMonoidal C) :
    Nonempty (x.Gauge (trivial C)) :=
  gauge_iff.mpr (FormalAssociator.rigidity_of_subsingleton_H3 k x.toFormalAssociator)

end FormalMonoidal
end CatLib.DavydovYetter
