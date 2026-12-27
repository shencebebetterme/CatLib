/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:35:59 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalRestriction
public import CatLib.FusionCategory.Center.Sections
public import CatLib.FusionCategory.Morita.TranslationDifference
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility

/-! # Extending comparisons from the positive section

A tensor automorphism acts on every central object by its component on the
underlying object. This extends characters from the positive section without a
nondegeneracy assumption and permits a prescribed comparison on that section.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory

namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace TensorIdentityAut

/-- The action on underlying objects lifts to the center. -/
def onCenter (s : TensorIdentityAut C) : TensorIdentityAut (Center C) := by
  let e : 𝟭 (Center C) ≅ 𝟭 (Center C) :=
    NatIso.ofComponents (fun Z =>
      letI : IsIso (s.centralEnd Z).f := inferInstanceAs (IsIso (s.app Z.1))
      Center.isoMk (s.centralEnd Z))
      (fun f => Center.ext _ _ (s.naturality f.f))
  refine ⟨Aut.of e, show e.hom.IsMonoidal from isMonoidal_of_tensor e.hom ?_⟩
  intro X Y
  change 𝟙 _ ≫ s.centralEnd (X ⊗ Y) = (s.centralEnd X ⊗ₘ s.centralEnd Y) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact Center.ext _ _ (s.app_tensor X.1 Y.1)

@[simp] theorem onCenter_app (s : TensorIdentityAut C) (Z : Center C) :
    s.onCenter.app Z = s.centralEnd Z := rfl

theorem onCenter_positive [BraidedCategory C] (s : TensorIdentityAut C) (X : C) :
    s.onCenter.app ((Center.ofBraided C).obj X) = (Center.ofBraided C).map (s.app X) := rfl

end TensorIdentityAut

namespace FusionCenter

variable [BraidedCategory C] {D : Type*} [Category* D] [MonoidalCategory D]
  {F G : Center C ⥤ D} [F.Monoidal] [G.Monoidal] [F.Full] [F.Faithful]
local notation "P" => Center.ofBraided C

/-- Correct a monoidal comparison to realize any prescribed restriction to the
positive section. The negative section is left unconstrained. -/
theorem exists_iso_of_positive (v₀ : F ≅ G) [v₀.hom.IsMonoidal]
    (a : P ⋙ F ≅ P ⋙ G) [a.hom.IsMonoidal] :
    ∃ v : F ≅ G, v.hom.IsMonoidal ∧ ∀ X, v.hom.app ((P).obj X) = a.hom.app X := by
  let : (Functor.isoWhiskerLeft P v₀).hom.IsMonoidal :=
    inferInstanceAs (Functor.whiskerLeft P v₀.hom).IsMonoidal
  obtain ⟨s, hs, _⟩ := TensorIdentityAut.existsUnique_of_fullyFaithful a
    (Functor.isoWhiskerLeft P v₀)
  let r := s.onCenter
  let v := F.leftUnitor.symm ≪≫ Functor.isoWhiskerRight r.val.asIso F ≪≫ F.leftUnitor ≪≫ v₀
  refine ⟨v, ?_, fun X => ?_⟩
  · exact inferInstanceAs (F.leftUnitor.inv ≫ Functor.whiskerRight r.val.asIso.hom F ≫
      F.leftUnitor.hom ≫ v₀.hom).IsMonoidal
  · change 𝟙 _ ≫ F.map (r.app ((P).obj X)) ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp, Category.id_comp]
    exact (hs X).symm

end FusionCenter
end CatLib
