/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:24:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairEvaluation

/-! # The exterior action of C and its dual (EGNO 7.16.1)

The pair (X,F) acts by first translating by X, then evaluating F. The
outer evaluation explains the order of composition in the dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace PairEvaluation
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

local notation "D" => DualModuleCategory C M k
local notation "A" => C × DualModuleCategory C M k
local notation "E" => RightExactLinearFunctor k M M
set_option quotPrecheck false
local notation "act" P:max => (P : A).2.unmop.obj.toFunctor

local instance translation_rex (X : C) : PreservesFiniteColimits (actionLeft M X) :=
  (actionLeft_exact X).2

/-- Linear right exact translations followed by evaluation. -/
def pure : A ⥤ E where
  obj P := by
    let : PreservesFiniteColimits (act P) := P.2.unmop.property.1
    let : (act P).Linear k := P.2.unmop.property.2
    exact ⟨actionLeft M P.1 ⋙ act P, ⟨inferInstanceAs
      (PreservesFiniteColimits (actionLeft M P.1 ⋙ act P)), inferInstance⟩⟩
  map {P Q} f := ⟨{
    app m := (act P).map (f.1 ⊵ₗ m) ≫ f.2.unmop.hom.hom.app (Q.1 ⊙ₗ m)
    naturality {m n} g := by
      change (act P).map (P.1 ⊴ₗ g) ≫ _ =
        ((act P).map (f.1 ⊵ₗ m) ≫ _) ≫ (act Q).map (Q.1 ⊴ₗ g)
      rw [Category.assoc, ← f.2.unmop.hom.hom.naturality,
        ← (act P).map_comp_assoc, ← (act P).map_comp_assoc, action_exchange] }⟩
  map_id P := by
    apply ObjectProperty.hom_ext
    ext m
    change (act P).map (𝟙 P.1 ⊵ₗ m) ≫ 𝟙 _ = 𝟙 _
    simp
  map_comp {P Q U} f g := by
    apply ObjectProperty.hom_ext
    ext m
    change (act P).map ((f.1 ≫ g.1) ⊵ₗ m) ≫ f.2.unmop.hom.hom.app _ ≫ g.2.unmop.hom.hom.app _ =
      ((act P).map _ ≫ f.2.unmop.hom.hom.app _) ≫ (act Q).map _ ≫ g.2.unmop.hom.hom.app _
    rw [comp_actionHomLeft, Functor.map_comp, Category.assoc, Category.assoc,
      f.2.unmop.hom.hom.naturality_assoc]

local notation "P₀" => pure k C M

/-- The pair of units acts through the original action unitor. -/
def pureUnit : 𝟙_ E ≅ (P₀).obj (𝟙_ A) :=
  ObjectProperty.isoMk _ (actionUnitNatIso C M).symm

/-- Tensor comparison on the exterior action. -/
def pureTensor (P Q : A) :
    (P₀).obj P ⊗ (P₀).obj Q ≅ (P₀).obj (P ⊗ Q) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun m => (pairAssoc P Q m).symm) (by
    intro m n g
    have h := join_natural (𝟙 P.1) (𝟙 Q.1) (𝟙 Q.2.unmop.obj) g
    change (act P).map (P.1 ⊴ₗ (act Q).map (Q.1 ⊴ₗ g)) ≫
      (act P).map (join P.1 Q.1 Q.2.unmop.obj n) =
      (act P).map (join P.1 Q.1 Q.2.unmop.obj m) ≫ (act P).map ((act Q).map ((P.1 ⊗ Q.1) ⊴ₗ g))
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg (act P).map
    have id_app (G : ModuleFunctor C M M) (n : M) :
        (ModuleFunctor.Hom.hom (𝟙 G)).app n = 𝟙 _ := rfl
    simpa only [id_actionHom, id_tensorHom_id, id_app, Category.comp_id] using h))

theorem pureTensor_app (P Q : A) (m : M) :
    (pureTensor k C M P Q).hom.hom.app m = (act P).map (join P.1 Q.1 Q.2.unmop.obj m) := rfl

end PairEvaluation
end CatLib.DualModuleCategory
