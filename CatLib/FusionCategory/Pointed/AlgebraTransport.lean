/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:46:02 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.AlgebraSubobjects

/-! # Transport of actual pointed subalgebras

A fully faithful braided tensor functor transports the whole lattice
of pointed subalgebras. The transported subobject is independent of
the chosen identification of the ambient algebra, since it is
characterized by the commuting triangle over that algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory CondensableAlgebraClass
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [BraidedCategory C] [BraidedCategory D]

theorem existsUnique_iso_over_of_pointed {A B Z : C} [MonObj A] [MonObj B] [MonObj Z]
    (a : IsConnectedEtaleAlgebraObject k A) (b : IsConnectedEtaleAlgebraObject k B)
    (z : IsConnectedEtaleAlgebraObject k Z) (p : pointedSubcategory A)
    (h : of a = of b) (j : Mon.mk A ⟶ Mon.mk Z) (i : Mon.mk B ⟶ Mon.mk Z) :
    ∃! u : Mon.mk A ≅ Mon.mk B, u.hom ≫ i = j := by
  obtain ⟨f, ⟨m, eq⟩, uniq⟩ := (a.existsUnique_factor_iff_support_le b z p j.hom i.hom).mpr
    (a.invertibleSupport_mono b h.le)
  let := a.isIso_of_fpDim b f (congrArg fpDim h)
  refine ⟨Mon.mkIso' (asIso f), Mon.Hom.ext eq, fun v hv => ?_⟩
  exact Iso.ext (Mon.Hom.ext (uniq v.hom.hom ⟨inferInstance, congrArg Mon.Hom.hom hv⟩))

section Embedding

variable (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    {Z : C} [MonObj Z] {W : D} [MonObj W]
    (z : IsConnectedEtaleAlgebraObject k Z) (w : IsConnectedEtaleAlgebraObject k W)
    (h : mapEmbedding F ff (of z) = of w)

/-- No choice of algebra isomorphism between F(Z) and W enters this map. -/
def mapPointedSubalgebras (h : mapEmbedding F ff (of z) = of w) :
    pointedEtaleSubalgebras k Z ≃o pointedEtaleSubalgebras k W :=
  z.pointedSubobjectOrderIso.trans ((mapEmbeddingIic F ff (pointedPart (of z))).trans
    ((Set.orderIsoOfEq _ _ (congrArg Set.Iic
      ((pointedPart_mapEmbedding F ff (of z)).symm.trans (congrArg pointedPart h)))).trans
      w.pointedSubobjectOrderIso.symm))

@[simp] theorem mapPointedSubalgebras_class (P : pointedEtaleSubalgebras k Z) :
    of (z.mapPointedSubalgebras F ff w h P).property.1 =
      mapEmbedding F ff (of P.property.1) := by
  rw [← pointedSubobjectOrderIso_val w]
  simp only [mapPointedSubalgebras, OrderIso.trans_apply, OrderIso.apply_symm_apply]
  rfl

theorem mapPointedSubalgebras_support (P : pointedEtaleSubalgebras k Z) :
    (z.mapPointedSubalgebras F ff w h P).property.1.invertibleSupport =
      P.property.1.invertibleSupport.map (Units.map (Skeleton.monoidHom F)) := by
  change (support (of (z.mapPointedSubalgebras F ff w h P).property.1)).val = _
  rw [mapPointedSubalgebras_class, support_mapEmbedding]
  rfl

/-- For *every* identification of the target with W, the canonical
transport represents exactly the functorial image of the inclusion. -/
theorem mapPointedSubalgebras_over (P : pointedEtaleSubalgebras k Z)
    (e : F.mapMon.obj (Mon.mk Z) ≅ Mon.mk W) :
    ∃! u : F.mapMon.obj (P.val : Mon C) ≅
        ((z.mapPointedSubalgebras F ff w h P).val : Mon D),
      u.hom ≫ (z.mapPointedSubalgebras F ff w h P).val.arrow =
        F.mapMon.map P.val.arrow ≫ e.hom := by
  have p : pointedSubcategory (F.obj (P.val : Mon C).X) := by
    rw [← pointedPart_of_eq_self_iff (P.property.1.map F ff), ← mapEmbedding_of F ff,
      pointedPart_mapEmbedding, (pointedPart_of_eq_self_iff P.property.1).mpr P.property.2]
  exact (P.property.1.map F ff).existsUnique_iso_over_of_pointed _ w p
    (z.mapPointedSubalgebras_class F ff w h P).symm _ _

end Embedding
end CatLib.IsConnectedEtaleAlgebraObject
