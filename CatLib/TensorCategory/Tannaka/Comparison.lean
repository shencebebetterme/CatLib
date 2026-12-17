/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:16:30 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.RegularBasis
public import Mathlib.RepresentationTheory.FDRep

/-! # The comparison functor to finite-dimensional representations

An action `ρ : G → Aut⊗(F)` gives a strong tensor lift of `F` through
`FDRep k G`. The linear maps and tensor constraints remain those of `F`.
If `F` is braided, the lifted functor is braided as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe w u v s
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {G : Type s} [Group G] {F : C ⥤ ModuleCat.{w} k} [F.Monoidal]
  (ρ : G →* TensorAut F) (fin : ∀ X, FiniteDimensional k (F.obj X))

/-- The pointwise action `g ↦ ρ(g)_X`. -/
def representation (X : C) : Representation k G (F.obj X) where
  toFun g := ((ρ g).asIso.hom.hom.app X).hom
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- The lift of `F` to representations has exactly the same underlying
spaces and linear maps. -/
def comparison : C ⥤ FDRep k G where
  obj X := @FDRep.of k G _ _ (F.obj X) _ _ (fin X) (representation ρ X)
  map f := ⟨InducedCategory.homMk (F.map f), fun g =>
    InducedCategory.hom_ext ((ρ g).asIso.hom.hom.naturality f).symm⟩
  map_id X := Action.hom_ext _ _ (InducedCategory.hom_ext (F.map_id X))
  map_comp f g := Action.hom_ext _ _ (InducedCategory.hom_ext (F.map_comp f g))

@[simp] theorem comparison_forget :
    comparison ρ fin ⋙ Action.forget (FGModuleCat k) G ⋙
      forget₂ (FGModuleCat k) (ModuleCat k) = F := rfl

instance [F.Faithful] : (comparison ρ fin).Faithful where
  map_injective h := F.map_injective (congrArg (fun f => f.hom.hom) h)

instance [Preadditive C] [F.Additive] : (comparison ρ fin).Additive where
  map_add := fun {_ _ _ _} => Action.hom_ext _ _ (InducedCategory.hom_ext F.map_add)

instance [Preadditive C] [Linear k C] [F.Linear k] : (comparison ρ fin).Linear k where
  map_smul := fun f c => Action.hom_ext _ _ (InducedCategory.hom_ext (F.map_smul c f))

/-- The unit and tensorator are equivariant by the definition of
a monoidal natural transformation. -/
def comparisonCore : (comparison ρ fin).CoreMonoidal where
  εIso := Action.mkIso (InducedCategory.isoMk (Functor.Monoidal.εIso F)) fun g =>
    InducedCategory.hom_ext ((Category.id_comp (ε F)).trans (ρ g).asIso.hom.isMonoidal.unit.symm)
  μIso X Y := Action.mkIso (InducedCategory.isoMk (Functor.Monoidal.μIso F X Y)) fun g =>
    InducedCategory.hom_ext ((ρ g).asIso.hom.isMonoidal.tensor X Y).symm
  μIso_hom_natural_left := fun f Z =>
    Action.hom_ext _ _ (InducedCategory.hom_ext (μ_natural_left F f Z))
  μIso_hom_natural_right := fun X f =>
    Action.hom_ext _ _ (InducedCategory.hom_ext (μ_natural_right F X f))
  associativity X Y Z := by
    apply Action.hom_ext
    simp only [Action.comp_hom, Action.associator_hom_hom]
    exact InducedCategory.hom_ext (associativity F X Y Z)
  left_unitality X := by
    apply Action.hom_ext
    rw [Action.leftUnitor_hom_hom]
    exact InducedCategory.hom_ext (left_unitality F X)
  right_unitality X := by
    apply Action.hom_ext
    rw [Action.rightUnitor_hom_hom]
    exact InducedCategory.hom_ext (right_unitality F X)

instance : (comparison ρ fin).Monoidal := (comparisonCore ρ fin).toMonoidal

section Braided
variable [BraidedCategory C] {V : C ⥤ ModuleCat.{w} k} [V.Braided]
  (σ : G →* TensorAut V) (fv : ∀ X, FiniteDimensional k (V.obj X))

instance : (comparison σ fv).Braided where
  braided X Y := Action.hom_ext _ _
    (InducedCategory.hom_ext (Functor.LaxBraided.braided (F := V) X Y))

end Braided
end CatLib.Tannaka
