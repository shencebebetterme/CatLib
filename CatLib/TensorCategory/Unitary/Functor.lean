/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:46:20 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Unitary monoidal functors and adjoints of transformations -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]

/-- Essential surjectivity witnessed by unitary isomorphisms. -/
def UnitaryEssSurj [DaggerCategory D] (F : C ⥤ D) : Prop :=
  ∀ Y, ∃ X, ∃ i : F.obj X ≅ Y, IsUnitaryIso i

theorem UnitaryEssSurj.essSurj [DaggerCategory D] {F : C ⥤ D} (h : UnitaryEssSurj F) :
    F.EssSurj :=
  ⟨fun Y => by obtain ⟨X,i,_⟩ := h Y; exact ⟨X,⟨i⟩⟩⟩

/-- A dagger functor with unitary structure maps. -/
structure IsUnitary {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [DaggerCategory C] [DaggerCategory D] (F : C ⥤ D) [F.Monoidal] : Prop where
  map : PreservesDagger F
  unit : dagger (ε F) = η F
  tensor (X Y : C) : dagger (μ F X Y) = δ F X Y

/-- Unitary tensor functors compose without any finiteness assumptions. -/
theorem IsUnitary.comp {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory E]
    [DaggerCategory A] [DaggerCategory B] [DaggerCategory E]
    {F : A ⥤ B} {G : B ⥤ E} [F.Monoidal] [G.Monoidal]
    (f : IsUnitary F) (g : IsUnitary G) : IsUnitary (F ⋙ G) := by
  refine ⟨fun u => by simp only [Functor.comp_map, f.map, g.map], ?_, ?_⟩
  · rw [comp_ε, comp_η, DaggerCategory.dagger_comp, g.unit, ← g.map, f.unit]
  · intro X Y
    rw [comp_μ, comp_δ, DaggerCategory.dagger_comp, g.tensor, ← g.map, f.tensor]

variable [MonoidalCategory C] [MonoidalCategory D] [DaggerCategory C] [DaggerCategory D]
variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (u : IsUnitary F) (v : IsUnitary G)

/-- The pointwise adjoint is natural for dagger functors. -/
def adjoint (u : IsUnitary F) (v : IsUnitary G) (a : F ⟶ G) : G ⟶ F where
  app X := dagger (a.app X)
  naturality X Y f := by
    have e := congrArg dagger (a.naturality (dagger f))
    rw [u.map, v.map] at e
    simpa using e.symm

instance adjoint_monoidal [UnitaryMonoidalCategory D] (a : F ⟶ G) [a.IsMonoidal] :
    (adjoint u v a).IsMonoidal where
  unit := by
    have e := congrArg dagger (NatTrans.IsMonoidal.unit (τ := a))
    rw [DaggerCategory.dagger_comp, u.unit, v.unit] at e
    apply (cancel_mono (η F)).mp
    change (ε G ≫ dagger (a.app _)) ≫ _ = _
    simp only [Category.assoc, e, Functor.Monoidal.ε_η]
  tensor X Y := by
    have e := congrArg dagger (NatTrans.IsMonoidal.tensor (τ := a) X Y)
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, u.tensor, v.tensor,
      UnitaryMonoidalCategory.tensor_dagger] at e
    apply (cancel_mono (δ F X Y)).mp
    dsimp [adjoint]
    simp only [Category.assoc, e, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc,
      Category.comp_id]

end CatLib.Unitary
