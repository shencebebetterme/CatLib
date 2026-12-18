/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:19:38 +08:00
-/
module

public import CatLib.FusionCategory.Braid.LabelProjectors

/-! # Transport of isotypic projections under a relabelling -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid.Labels
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k A C : Type*} [Field k] [IsAlgClosed k] [CommGroup A]
    [Category* C] [BraidedFusionCategory k C]

variable {D : Type*} [Category* D] [Abelian D] (L : Labels k C A)

theorem transport (F U : C ⥤ D) [F.Additive] [U.Additive] [U.Full] [U.Faithful]
    (t : A ≃* A) (r : ∀ i, Nonempty (F.obj (L.e i).rep ≅ U.obj (L.e (t i)).rep))
    (Y : C) (u : F.obj Y ⟶ U.obj Y) (i : A) :
    u ≫ U.map (L.p Y (t i)) = F.map (L.p Y i) ≫ u := by
  apply Semisimple.map_ext_simple F (IsMultifusionCategory.semisimple (k := k) Y)
  intro l f
  obtain ⟨j,rfl⟩ := L.e.surjective l
  let a := (r j).some
  let g := U.preimage (a.inv ≫ F.map f ≫ u)
  have h : F.map f ≫ u = a.hom ≫ U.map g := by
    unfold g
    rw [U.map_preimage,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,← Category.assoc _ (F.map _),← F.map_comp,h,Category.assoc,
    ← U.map_comp,L.comp_p,L.comp_p]
  by_cases e : j = i
  · subst j
    simp only [ite_true,h]
  · simp [t.injective.ne e,e]

end CatLib.DiagonalBraid.Labels
