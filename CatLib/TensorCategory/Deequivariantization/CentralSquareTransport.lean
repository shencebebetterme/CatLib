/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:57:08 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralSquare

/-! # Transport of a central square along a tensor equivalence

For a tensor equivalence, testing the crossing against image objects
already gives a morphism of the Drinfeld center. This reverses the
passage from a monoidal comparison in the center to a central square.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralSquare
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {R C D : Type*} [Category* R] [Category* C] [Category* D]
    [MonoidalCategory R] [BraidedCategory R] [MonoidalCategory C] [MonoidalCategory D]
    {J : R ⥤ Center C} {K : R ⥤ Center D} {F : C ⥤ D}
    [J.Braided] [K.Braided] [F.Monoidal] [F.IsEquivalence] (s : CentralSquare J K F)

local notation "H" => J ⋙ FusionCenter.mapEquivalence F

/-- The component of a central square as an isomorphism of central objects. -/
def transportAt (V : R) : K.obj V ≅ (H).obj V := by
  let f : K.obj V ⟶ (H).obj V :=
    ⟨s.iso.hom.app V, RelativeCenter.comm_of_image F (X := K.obj V)
      (Y := (H).obj V) (s.iso.hom.app V) (fun X => by
      change _ ≫ (RelativeCenter.extendedCrossing F
        (RelativeHalfBraiding.ofTensorFunctor F (J.obj V))).hom.app (F.obj X) = _
      rw [RelativeCenter.extendedCrossing_image]
      change _ ≫ μ F _ _ ≫ F.map _ ≫ δ F _ _ = _
      apply (cancel_mono (μ F X (J.obj V).1)).mp
      simp only [Category.assoc, δ_μ, Category.comp_id]
      exact (s.central V X).symm)⟩
  let : IsIso f.f := (inferInstance : IsIso (s.iso.hom.app V))
  exact Center.isoMk f

/-- The original comparison with its full central structure. -/
def transport : K ≅ (H) :=
  NatIso.ofComponents s.transportAt (fun f => Center.ext _ _ (s.iso.hom.naturality f))

instance : s.transport.hom.IsMonoidal :=
  (underlyingIso_monoidal_iff s.transport).mp s.monoidal

theorem nonempty_iff : Nonempty (CentralSquare J K F) ↔ MonoidallyIsomorphic K (H) :=
  ⟨fun ⟨p⟩ => ⟨p.transport, inferInstance⟩, fun ⟨e,_⟩ => ⟨ofEquivalence e⟩⟩

end CatLib.CentralSquare
