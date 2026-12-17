/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:11:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaRestriction

/-! # Equivariance of the comparison in the essential-surjectivity argument

Intertwining the endofunctor actions on the sources gives a module
equivalence of the two functor categories, for any target.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaIntertwiner
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] (e : C ⥤ E) [e.Monoidal]
    {M X : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* X] [Abelian X] [Linear k X] [MonoidalLeftAction E X]
    (Y : Type*) [Category* Y] [Abelian Y] [Linear k Y] [MonoidalLeftAction E Y]
    (K : (DualModuleCategory C M k)ᴹᵒᵖ ⥤ (DualModuleCategory E X k)ᴹᵒᵖ) [K.Monoidal]
    (J : letI := RestrictAction.action e X; RightExactModuleFunctor C M X k)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "S" => RightExactModuleFunctor E X Y k

variable (s : letI := RestrictAction.action e X; MoritaIntertwiner (k := k) e K J.obj)

local notation "W" => comparison e Y J
local notation "u" => lineator e Y K J s

include s in
/-- The comparison acts on the components of the given intertwiner. -/
theorem lineator_app (a : D) (F : S) (m : M) :
    letI := RestrictAction.action e X
    letI := RestrictAction.action e Y
    letI := RestrictAction.action K (RightExactModuleFunctor E X Y k)
    ((u) a F).hom.hom.hom.app m = F.obj.toFunctor.map ((s.iso a).hom.hom.app m) := by
  let := RestrictAction.action e X
  let := RestrictAction.action e Y
  let := RestrictAction.action K (RightExactModuleFunctor E X Y k)
  change 𝟙 _ ≫ F.obj.toFunctor.map _ ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp

/-- The intertwiner makes restriction followed by precomposition a
module functor for the acting category of endofunctors of M. -/
@[instance_reducible] def comparisonLinear :
    letI := RestrictAction.action e Y
    letI := RestrictAction.action K (RightExactModuleFunctor E X Y k)
    (W).LeftLinear D := by
  letI := RestrictAction.action e X
  letI := RestrictAction.action e Y
  letI := RestrictAction.action K (RightExactModuleFunctor E X Y k)
  letI : (W).LaxLeftLinear D := {
    μₗ a F := ((u) a F).hom
    μₗ_naturality_left := by
      intro a b f F
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change F.obj.toFunctor.map (J.obj.toFunctor.map (f.unmop.unmop.hom.hom.app m)) ≫
          ((u) b F).hom.hom.hom.app m = ((u) a F).hom.hom.hom.app m ≫
            F.obj.toFunctor.map ((K.map f).unmop.unmop.hom.hom.app (J.obj.toFunctor.obj m))
      rw [lineator_app, lineator_app, ← F.obj.toFunctor.map_comp, ← F.obj.toFunctor.map_comp,
        s.natural]
    μₗ_naturality_right := by
      intro a F G f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change f.hom.hom.app _ ≫ ((u) a G).hom.hom.hom.app m =
        ((u) a F).hom.hom.hom.app m ≫ f.hom.hom.app _
      rw [lineator_app, lineator_app]
      exact (f.hom.hom.naturality ((s.iso a).hom.hom.app m)).symm
    μₗ_associativity := by
      intro a b F
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change ((u) (a ⊗ b) F).hom.hom.hom.app m ≫
          (F.obj.toFunctor.map ((δ K a b).unmop.unmop.hom.hom.app (J.obj.toFunctor.obj m)) ≫
            𝟙 _) = 𝟙 _ ≫ ((u) b F).hom.hom.hom.app (a.unmop.unmop.obj.toFunctor.obj m) ≫
              ((u) a (b ⊙ₗ F)).hom.hom.hom.app m
      rw [lineator_app, lineator_app, lineator_app, Category.comp_id, Category.id_comp,
        ← F.obj.toFunctor.map_comp, s.assoc, F.obj.toFunctor.map_comp]
      rfl
    μₗ_unitality := by
      intro F
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change 𝟙 _ = ((u) (𝟙_ D) F).hom.hom.hom.app m ≫
        F.obj.toFunctor.map ((η K).unmop.unmop.hom.hom.app (J.obj.toFunctor.obj m)) ≫ 𝟙 _
      rw [lineator_app, Category.comp_id, ← F.obj.toFunctor.map_comp, s.unit]
      exact (F.obj.toFunctor.map_id _).symm }
  letI (a : D) (F : S) : IsIso (μₗ (W) a F) := ((u) a F).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso (W)

/-- The induced comparison is a module equivalence if the two changes of
category are equivalences. -/
def comparisonEquivalence [e.IsEquivalence]
    (h : letI := RestrictAction.action e X; J.obj.toFunctor.IsEquivalence) :
    letI := RestrictAction.action e Y
    letI := RestrictAction.action K (RightExactModuleFunctor E X Y k)
    ModuleEquivalence D (RightExactModuleFunctor E X Y k) (RightExactModuleFunctor C M Y k) := by
  letI := RestrictAction.action e Y
  letI := RestrictAction.action K (RightExactModuleFunctor E X Y k)
  exact { toFunctor := W
          linear := comparisonLinear e Y K J s
          isEquivalence := comparison_isEquivalence e Y J h }

end CatLib.MoritaIntertwiner
