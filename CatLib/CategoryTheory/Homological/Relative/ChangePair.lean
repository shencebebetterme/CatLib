/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:02:13 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Transport
public import CatLib.CategoryTheory.Homological.Relative.Retracts
public import CatLib.CategoryTheory.Homological.Bar.ResolutionIndependence
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Equivalence of resolvent pairs

Changing presentations of the upper category along a linear
equivalence over the lower category preserves relative Ext.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {U : C ⥤ D} {V : E ⥤ D} {L : D ⥤ C} (a : L ⊣ U)
  (F : C ⥤ E) (e : F ⋙ V ≅ U)

namespace Bar

/-- The left adjoint in the new presentation is the original free
functor followed by the equivalence. -/
def transportedAdjunction [F.IsEquivalence] : L ⋙ F ⊣ V :=
  (a.comp F.asEquivalence.toAdjunction).ofNatIsoRight
    (Functor.isoWhiskerLeft F.asEquivalence.inverse e.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight F.asEquivalence.counitIso V ≪≫ V.leftUnitor)

include e in
theorem map_allowable {X Y : C} {f : X ⟶ Y} (h : Allowable U f) :
    Allowable V (F.map f) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨e.hom.app Y ≫ s ≫ e.inv.app X, ?_⟩
  change (F ⋙ V).map f ≫ _ ≫ (F ⋙ V).map f = (F ⋙ V).map f
  rw [assoc, assoc, e.hom.naturality_assoc, ← e.inv.naturality, reassoc_of% hs,
    ← e.hom.naturality_assoc, e.hom_inv_id_app, comp_id]

variable [F.IsEquivalence]

include a e in
theorem map_projective {X : C} (h : IsProjectiveRelativeTo U X) :
    IsProjectiveRelativeTo V (F.obj X) := by
  obtain ⟨Z, ⟨r⟩⟩ := (IsProjectiveRelativeTo.iff_retract_free a).mp h
  exact (projective_free (transportedAdjunction a F e) Z).of_retract (r.map F)

variable [Abelian C] [Abelian E] [F.Additive]

include a e in
theorem map_resolves {P : Augmented C} (h : P.Resolves U) :
    (P.map F).Resolves V :=
  h.map (fun _ => map_projective a F e) (fun _ _ _ => map_allowable F e)

variable (k : Type*) [CommRing k] [Linear k C] [Linear k E] [F.Linear k]

def mapHomEquiv (X Y : C) : (X ⟶ Y) ≃ₗ[k] (F.obj X ⟶ F.obj Y) :=
  LinearEquiv.ofBijective (F.mapLinearMap k) (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.bijective

theorem mapHomEquiv_natural {X Y Z : C} (f : X ⟶ Y) (g : F.obj Y ⟶ F.obj Z) :
    (mapHomEquiv F k X Z).symm (F.map f ≫ g) = f ≫ (mapHomEquiv F k Y Z).symm g := by
  obtain ⟨g, rfl⟩ := (mapHomEquiv F k Y Z).surjective g
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq]
  exact (F.map_comp f g).symm

variable [Preadditive D] [U.Faithful] [U.Additive] [V.Faithful] [V.Additive]
  [V.PreservesMonomorphisms] [V.PreservesEpimorphisms]

/-- Relative Ext is invariant under linear equivalence over `D`. -/
def changePair (X Y : C) (n : ℕ) :
    relativeExt (transportedAdjunction a F e) (F.obj X) k (F.obj Y) n ≃ₗ[k]
      relativeExt a X k Y n :=
  let P := augmented a.counit X
  (Augmented.resolutionEquiv k (map_resolves a F e (resolution a X))
    (resolution (transportedAdjunction a F e) (F.obj X)) (Iso.refl _) (F.obj Y) n).trans
    (P.transfer k F (fun Z => (mapHomEquiv F k Z Y).symm)
      (fun _ _ f t => mapHomEquiv_natural F k f t) n)

end Bar

end CatLib
