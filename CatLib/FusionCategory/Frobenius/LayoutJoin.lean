/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:08:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskLayout

/-! # Joining arbitrary disk layouts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I C : Type*} [Category* C] [MonoidalCategory C] {F : I → C}
    {X Y Z U : C}


namespace Layout

def join (L : Layout F X) (M : Layout F Y) : Layout F (X ⊗ Y) :=
  ⟨L.size+M.size,concat L.colors M.colors,
    (L.map ⊗ₘ M.map) ≫ (concatIso F L.colors M.colors).hom⟩

def empty (F : I → C) : Layout F (𝟙_ C) := ⟨0,Fin.elim0,𝟙 _⟩

theorem pre_pre (L : Layout F X) (f : Y ⟶ X) (g : Z ⟶ Y) :
    (L.pre F f).pre F g = L.pre F (g ≫ f) := by simp [pre]

theorem pre_id (L : Layout F X) : L.pre F (𝟙 X) = L := by simp [pre]

theorem pre_join (L : Layout F X) (M : Layout F Y) (f : Z ⟶ X) :
    (L.pre F f).join M = (L.join M).pre F (f ▷ Y) := by
  apply congrArg (Layout.mk (F := F) _ (concat L.colors M.colors))
  simp only [join,pre,whiskerRight_comp_tensorHom_assoc]

theorem join_pre (L : Layout F X) (M : Layout F Y) (f : Z ⟶ Y) :
    L.join (M.pre F f) = (L.join M).pre F (X ◁ f) := by
  apply congrArg (Layout.mk (F := F) _ (concat L.colors M.colors))
  simp only [join,pre,whiskerLeft_comp_tensorHom_assoc]

theorem join_empty (L : Layout F X) :
    L.join (empty F) = L.pre F (ρ_ X).hom := by
  apply congrArg (Layout.mk (F := F) _ L.colors)
  change (L.map ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ L.map
  rw [tensorHom_id,rightUnitor_naturality]

theorem assoc (L : Layout F X) (M : Layout F Y) (R : Layout F Z) :
    (L.join M).join R = (L.join (M.join R)).pre F (α_ X Y Z).hom := by
  let f := (L.map ⊗ₘ M.map) ⊗ₘ R.map
  calc
    _ = (leftLayout F L.colors M.colors R.colors).pre F f := by
      apply congrArg (Layout.mk (F := F) _ (concat (concat L.colors M.colors) R.colors))
      simp only [join,leftLayout,f,← Category.assoc,tensorHom_comp_whiskerRight]
    _ = _ := by
      rw [layouts]
      apply congrArg (Layout.mk (F := F) _ (concat L.colors (concat M.colors R.colors)))
      simp only [join,rightLayout,f,associator_naturality_assoc,
        tensorHom_comp_whiskerLeft_assoc]

theorem isIso_join (L : Layout F X) (M : Layout F Y) [IsIso L.map] [IsIso M.map] :
    IsIso (L.join M).map := by
  dsimp [join]
  infer_instance

end Layout
end CatLib.Frobenius.Disk
