/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:01:42 +08:00
-/
module

public import CatLib.TensorCategory.Center.CanonicalOperations
public import CatLib.TensorCategory.Module.InducedUnitTransport

/-! # A scalar character associated to a trivial lift -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category MonObj
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open FusionCenter ActionEnd
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FiniteTensorCategory k C]
    {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "L" => TensorFunctor.inducedUnitAlgebra a
local notation "U" => Center.forget C

/-- A symmetry of the canonical algebra is detected by the action
on a tensor invertible simple object. -/
theorem canonical_character (i : (L) ≅ (L)) :
    ∃ m : C, IsTensorInvertible m ∧
      ((L).X.2.β m).hom ≫ m ◁ a.counit.app (𝟙_ C) ≫ (ρ_ m).hom =
        (i.hom.hom.f ≫ a.counit.app (𝟙_ C)) ▷ m ≫ (λ_ m).hom := by
  let r := canonicalOperations a
  let j := (U).mapMon.mapIso i
  have d : r.DetectsZero := canonical_detects (k := k) a
  have e := canonical_interpolates (k := k) a
  obtain ⟨m,hm,w⟩ := r.exists_scalar (k := k) (r.restrict j.hom) d
    (r.detects_restrict d j) e (r.interpolates_restrict e j)
  have t : (r.restrict j.hom).atUnit = i.hom.hom.f ≫ a.counit.app (𝟙_ C) := by
    change (ρ_ _).inv ≫ i.hom.hom.f ▷ _ ≫ r.act.app (𝟙_ C) = _
    rw [← rightUnitor_inv_naturality_assoc]
    exact congrArg (i.hom.hom.f ≫ ·) (canonicalOperations_unit a)
  rw [t] at w
  exact ⟨m,hm,(assoc _ _ _).symm.trans w⟩

variable (K : C ⥤ C) [K.Monoidal] [K.IsEquivalence] (w : Center.forget C ≅ Center.forget C ⋙ K)
    [w.hom.IsMonoidal]

/-- The counit identity required to descend the crossing to all
morphisms between underlying objects of the center. -/
theorem scalar_of_trivial_lift :
    ∃ m : C, IsTensorInvertible m ∧
      ((L).X.2.β m).hom ≫ m ◁ a.counit.app (𝟙_ C) ≫ (ρ_ m).hom =
        (w.hom.app (L).X ≫ K.map (a.counit.app (𝟙_ C)) ≫ Functor.OplaxMonoidal.η K) ▷ m ≫
          (λ_ m).hom := by
  obtain ⟨i,h⟩ := TensorFunctor.induced_of_square_fac a a K w
  obtain ⟨m,t,u⟩ := canonical_character (k := k) a i
  change i.hom.hom.f ≫ a.counit.app (𝟙_ C) = _ at h
  exact ⟨m,t,by rw [u,h]⟩

end CatLib.CentralEnd
