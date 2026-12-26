/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.CentralMod.Fusion
public import CatLib.TensorCategory.FreeModule.CentralFull
public import CatLib.TensorCategory.FusionSubcategory

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Free modules over a connected central algebra -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj
  Module CategoryTheory.Semisimple
open scoped CategoryTheory.Obj

universe w v u

noncomputable section

namespace CatLib.TensorCategory

namespace CentralMod

open Center
open FreeMod (inc)

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] (L : Center M) [MonObj L]

/-- The underlying algebra of a separable algebra of the centre is separable. -/
theorem forget_isSeparableAlgebra (h : IsSeparableAlgebra L) :
    IsSeparableAlgebra L.1 := by
  obtain ⟨s, h1, h2, h3⟩ := h
  have e : μ[(forget M).obj L] = (forget M).map μ[L] := Category.id_comp _
  have k2 := congrArg (forget M).map h2
  have k3 := congrArg (forget M).map h3
  have w1 : ∀ {Y Z : Center M} (f : Y ⟶ Z),
      (forget M).map (L ◁ f) = (forget M).obj L ◁ (forget M).map f := fun _ => rfl
  have w2 : ∀ {Y Z : Center M} (f : Y ⟶ Z),
      (forget M).map (f ▷ L) = (forget M).map f ▷ (forget M).obj L := fun _ => rfl
  have w3 : (forget M).map (α_ L L L).hom =
      (α_ L.1 L.1 L.1).hom := rfl
  have w4 : (forget M).map (α_ L L L).inv =
      (α_ L.1 L.1 L.1).inv :=
    congrArg Iso.inv (Iso.ext (α := (forget M).mapIso (α_ L L L)) w3)
  simp only [Functor.map_comp, w1, w2, w3, w4] at k2 k3
  refine ⟨(forget M).map s, ?_, ?_, ?_⟩
  · rw [e]
    exact congrArg (forget M).map h1
  · rw [e]
    exact k2
  · rw [e]
    exact k3

variable [IsCommMonObj L] [Preadditive M] [MonoidalPreadditive M] (k : Type w) [Field k]
  [Linear k M] [MonoidalLinear k M]

/-- The morphisms of retracts between two free modules are those of free modules. -/
def freeHomEquiv (x : M) :
    ((free L).obj x ⟶ 𝟙_ (ProjMod L.1)) ≃ₗ[k] (x ⟶ (forget M).obj L) where
  toFun f := f.f.hom ≫ (λ_ L.1).hom
  invFun g := (toKaroubi (FreeMod L.1)).map
    (⟨g ≫ (λ_ L.1).inv⟩ :
      (FreeMod.of x : FreeMod L.1) ⟶ FreeMod.of (𝟙_ M))
  map_add' f g := Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := Linear.smul_comp _ _ _ _ _ _
  left_inv f := Karoubi.Hom.ext (FreeMod.hom_ext (by
    change (f.f.hom ≫ _) ≫ _ = f.f.hom
    rw [Category.assoc, Iso.hom_inv_id]
    exact Category.comp_id _))
  right_inv g := by
    change (g ≫ _) ≫ _ = g
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [AdmitsFusion k M]

end CentralMod

end CatLib.TensorCategory

end
