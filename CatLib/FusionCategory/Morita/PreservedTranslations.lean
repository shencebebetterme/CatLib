/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:25:50 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ComparisonProduct

/-! # Equality of central translation comparisons

The identity bimodule functor preserves two translation comparisons
exactly when the corresponding isomorphisms to a fixed transport agree.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]

namespace CentralTranslationComparison

/-- Two comparisons of the same translations agree precisely when
they give the same map into a fixed third comparison. -/
theorem preservedBy_id_iff {E : Type (u+1)} [Category.{u} E] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    (p : M.HasInverse) {F H : Center C ⥤ Center E} [F.Monoidal] [H.Monoidal]
    {a b : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor E)}
    {c : CentralTranslationComparison M.carrier (H ⋙ CenterOpposite.functor E)}
    {v w : F ≅ H} (hv : a.Intertwines c v.hom) (hw : b.Intertwines c w.hom) :
    a.PreservedBy b (BimoduleFunctor.id C E M.carrier) ↔ v = w := by
  constructor
  · intro h
    apply Iso.ext
    apply hv.unique p
    intro Z m
    have e := h Z m
    change 𝟙 _ ≫ (a.iso Z m).hom = (b.iso Z m).hom ≫ 𝟙 _ at e
    rw [Category.id_comp, Category.comp_id] at e
    rw [e]
    exact hw Z m
  · rintro rfl Z m
    change 𝟙 _ ≫ (a.iso Z m).hom = (b.iso Z m).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    let : IsIso (v.hom.app Z).f := inferInstanceAs (IsIso ((Center.forget E).map (v.hom.app Z)))
    exact (cancel_mono (m ⊴ᵣ (v.hom.app Z).f)).mp ((hv Z m).trans (hw Z m).symm)

end CentralTranslationComparison

end CatLib
