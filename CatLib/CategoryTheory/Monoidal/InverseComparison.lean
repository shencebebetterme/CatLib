/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:23:55 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Cancelling a monoidal equivalence in a comparison -/

@[expose] public section
namespace CatLib
open CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {F : C ⥤ E} {G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
  (H : D ≌ E) [H.functor.Monoidal] [H.inverse.Monoidal] [H.IsMonoidal]

/-- Transporting a monoidal isomorphism across the inverse of an
equivalence preserves its unit and tensor compatibility. -/
theorem compInverseIso_monoidal (i : F ≅ G ⋙ H.functor) [i.hom.IsMonoidal] :
    (Iso.compInverseIso (H := H) i).hom.IsMonoidal := by
  have : H.unitIso.hom.IsMonoidal := inferInstanceAs H.unit.IsMonoidal
  simp only [Iso.compInverseIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

open MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

omit [MonoidalCategory C] [F.LaxMonoidal] [G.LaxMonoidal] in
/-- Compatibility of a comparison with a prescribed evaluation at the
unit survives passage across an inverse tensor equivalence. -/
theorem compInverseIso_evaluation (i : F ≅ G ⋙ H.functor) {X : C}
    (m : G.obj X ⟶ 𝟙_ D) (p : F.obj X ⟶ 𝟙_ E)
    (h : i.hom.app X ≫ H.functor.map m = p ≫ ε H.functor) :
    (Iso.compInverseIso (H := H) i).inv.app X ≫ H.inverse.map p =
      m ≫ ε H.inverse := by
  have e : H.unit.app (𝟙_ D) = ε H.inverse ≫ H.inverse.map (ε H.functor) := by
    have h₀ := NatTrans.IsMonoidal.unit (τ := H.unit)
    rwa [Functor.LaxMonoidal.comp_ε,Functor.LaxMonoidal.id_ε,Category.id_comp] at h₀
  have l : i.inv.app X ≫ p ≫ ε H.functor = H.functor.map m := by
    rw [← h, i.inv_hom_id_app_assoc]
  apply (cancel_mono (H.inverse.map (ε H.functor))).mp
  simp only [Iso.compInverseIso_inv_app,Category.assoc,← H.inverse.map_comp,l]
  change H.unit.app (G.obj X) ≫ (H.functor ⋙ H.inverse).map m =
    m ≫ ε H.inverse ≫ H.inverse.map (ε H.functor)
  rw [← H.unit.naturality,e]
  rfl

end CatLib
