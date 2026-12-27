/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:01:52 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepKernel
public import CatLib.TensorCategory.Equivariantization.RepObject

/-! # Equivariant evaluation on a space of morphisms

Every map of underlying objects is the value at a column of an
equivariant map from the tensor product with a representation.
The representation lives in the universe of the field even when the
morphisms of the tensor category live in another universe.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k G : Type u} [Field k] [Group G] {C : Type*} [Category* C]
    [TensorCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

local notation "E" => EquivariantObject G C
local notation "P" V => RegularRep.object C V
local notation "j" V => FiniteCopower.ι k V (𝟙_ C)

variable (k) in
/-- Realize all underlying morphisms at once by equivariant evaluation. -/
theorem exists_equivariantEvaluation (X Y : E) :
    ∃ (V : FDRep k G) (e : V ≃ₗ[k] (X.obj ⟶ Y.obj)) (p : (P V) ⊗ X ⟶ Y),
      ∀ v : V, (j V) v ▷ X.obj ≫ p.hom = (λ_ X.obj).hom ≫ e v := by
  obtain ⟨V,e,d⟩ := exists_homRepresentation k X Y
  let l : V →ₗ[k] (𝟙_ C ⊗ X.obj ⟶ Y.obj) :=
    { toFun v := (λ_ X.obj).hom ≫ e v
      map_add' x y := by rw [map_add, Preadditive.comp_add]
      map_smul' r v := by rw [map_smul, Linear.comp_smul, RingHom.id_apply] }
  let p := FiniteCopower.mapDesc k V (𝟙_ C) (tensorRight X.obj) l
  have col (v : V) : (j V) v ▷ X.obj ≫ p = (λ_ X.obj).hom ≫ e v :=
    FiniteCopower.map_ι_mapDesc k V (𝟙_ C) (tensorRight X.obj) l v
  have fixed (g : G) : translate g ((P V) ⊗ X) Y p = p := by
    apply FiniteCopower.hom_ext_right k V (𝟙_ C) X.obj
    intro v
    obtain ⟨w,rfl⟩ := (Representation.apply_bijective V.ρ g).surjective v
    rw [← RegularRep.translate_ι C V g, ← translate_right g (𝟙_ E) (P V) X,
      ← translate_comp g ((𝟙_ E) ⊗ X) ((P V) ⊗ X) Y, col,
      translate_right, RegularRep.translate_ι, col]
    erw [translate_comp g ((𝟙_ E) ⊗ X) X Y, translate_hom g (λ_ X).hom, d]
    rfl
  exact ⟨V, e, ⟨p, fun g => (invariant_iff g _ _ _).mp (fixed g)⟩, col⟩

end CatLib.EquivariantObject
