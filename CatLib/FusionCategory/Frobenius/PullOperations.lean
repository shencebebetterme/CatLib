/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:47:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumDuality

/-! # Presented objects under a strong monoidal functor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C D : Type*} [Category* C] [Category* D] [FusionCategory k C]
    [MonoidalCategory D] {I S : Type} {L : I → C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame

theorem norm_along {X Y A B : C} (x : SumFrame L X) (y : SumFrame L Y)
    (l : Lattice k L d) (v : AbsoluteValue k ℝ≥0)
    (b : X ≅ A) (c : Y ≅ B) (f : A ⟶ B) :
    norm (along x b) (along y c) l v f = norm x y l v (b.hom ≫ f ≫ c.inv) := by
  apply le_antisymm
  · rw [norm_le_iff]
    intro i j
    simpa only [BlockFrame.entry,along,Category.assoc] using
      entry_le x y l v (b.hom ≫ f ≫ c.inv) i j
  · rw [norm_le_iff]
    intro i j
    simpa only [BlockFrame.entry,along,Category.assoc] using
      entry_le (along x b) (along y c) l v f i j

section
variable {X Y A B : C} (x : SumFrame L X) (y : SumFrame L Y)

theorem along_refl : along x (Iso.refl _) = x := by simp [along]

theorem along_trans (b : X ≅ A) (c : A ≅ B) :
    along (along x b) c = along x (b ≪≫ c) := by simp [along]

theorem tensor_along (b : X ≅ A) (c : Y ≅ B) :
    tensor (along x b) (along y c) = along (tensor x y) (b ⊗ᵢ c) := by
  simp only [along,tensor,tensorIso_hom,tensorIso_inv,tensorHom_comp_tensorHom,pair]

theorem along_left (b : X ≅ A) :
    tensor (along x b) y = along (tensor x y) (b ⊗ᵢ Iso.refl _) := by
  simpa only [along_refl] using tensor_along x y b (Iso.refl Y)

theorem along_right (c : Y ≅ B) :
    tensor x (along y c) = along (tensor x y) (Iso.refl _ ⊗ᵢ c) := by
  simpa only [along_refl] using tensor_along x y (Iso.refl X) c

theorem norm_first (l : Lattice k L d) (v : AbsoluteValue k ℝ≥0) (b : X ≅ A) (f : A ⟶ Y) :
    norm (along x b) y l v f = norm x y l v (b.hom ≫ f) := by
  simpa only [along_refl,Iso.refl_inv,Category.comp_id] using norm_along x y l v b (Iso.refl Y) f

theorem norm_second (l : Lattice k L d) (v : AbsoluteValue k ℝ≥0) (b : Y ≅ B) (f : X ⟶ B) :
    norm x (along y b) l v f = norm x y l v (f ≫ b.inv) := by
  simpa only [along_refl,Iso.refl_hom,Category.id_comp] using norm_along x y l v (Iso.refl X) b f

end

variable (F : D ⥤ C) [F.Monoidal] {X Y Z U : D}
    (x : SumFrame L (F.obj X)) (y : SumFrame L (F.obj Y))
    (z : SumFrame L (F.obj Z)) (t : SumFrame L (F.obj U))
    {u : FusionTree I} (e : u.obj L ≅ 𝟙_ C)

def product : SumFrame L (F.obj (X ⊗ Y)) := along (tensor x y) (μIso F X Y)

def neutral : SumFrame L (F.obj (𝟙_ D)) := along (unit e) (εIso F)

variable (h : WordLattice p δ ar w a) (hw : IsNonarchimedean w)

def Small (_ : WordLattice p δ ar w a) (f : X ⟶ Y) : Prop :=
  norm x y a w (F.map f) ≤ 1

theorem mapped_tensor {f : X ⟶ Y} {g : Z ⟶ U}
    (hf : Small F x y h f) (hg : Small F z t h g) :
    Small F (product F x z) (product F y t) h (f ⊗ₘ g) := by
  rw [Small,product,product,norm_along,μIso_hom,μIso_inv,map_tensor,Category.assoc,
    Category.assoc,μ_δ,Category.comp_id,μ_δ_assoc]
  exact (tensor_le x y z t h (F.map f) (F.map g)).trans (mul_le_one' hf hg)

omit [MonoidalCategory D] [F.Monoidal] in
theorem mapped_id : Small F x x h (𝟙 X) := by
  rw [Small,F.map_id]
  exact identity x h

include hw in
omit [MonoidalCategory D] [F.Monoidal] in
theorem mapped_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Small F x y h f) (hg : Small F y z h g) : Small F x z h (f ≫ g) := by
  rw [Small,F.map_comp]
  exact (comp x y z h hw _ _).trans (mul_le_one' hf hg)

theorem mapped_left {f : Y ⟶ Z} (hf : Small F y z h f) :
    Small F (product F x y) (product F x z) h (X ◁ f) := by
  rw [← id_tensorHom]
  exact mapped_tensor F x x y z h (mapped_id F x h) hf

theorem mapped_right {f : X ⟶ Y} (hf : Small F x y h f) :
    Small F (product F x z) (product F y z) h (f ▷ Z) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact mapped_tensor F x y z z h hf (mapped_id F z h)

variable [RightRigidCategory D] (b : ∀ i, Partner L i) (c : DualBounds b e a w)

include c in
theorem mapped_cup :
    Small F (neutral F e) (product F x (dualImage F b X x)) h (η_ X (Xᘁ)) := by
  rw [Small,neutral,product,norm_along]
  exact cup_le x (Paired.push (HasRightDual.exact (X := X)) F) c

include c in
theorem mapped_eval :
    Small F (product F (dualImage F b X x) x) (neutral F e) h (ε_ X (Xᘁ)) := by
  rw [Small,neutral,product,norm_along]
  exact eval_le x (Paired.push (HasRightDual.exact (X := X)) F) c

end SumFrame
end CatLib.Frobenius.FusionTree
