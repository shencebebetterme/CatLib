/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:30:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Polyad

/-! # Comonoidal structure on the centralizer polyad -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
def split (g : G) (X Y : C) : S.obj g (X ⊗ Y) ⟶ S.obj g X ⊗ S.obj g Y :=
  S.desc (fun _ a => stack (S.part X a) (S.part Y a))
    (fun _ _ a b f => stack_natural _ _ _ _ _ (S.natural X a b f) (S.natural Y a b f))

def counit (g : G) : S.obj g (𝟙_ C) ⟶ 𝟙_ C :=
  S.desc (fun A _ => trivial A) (by
    intro A B a b f
    rw [trivial,trivial,leftUnitor_naturality_assoc,rightUnitor_inv_naturality,assoc])

@[reassoc] theorem part_split (X Y : C) (a : S.P g A) :
    S.part (X ⊗ Y) a ≫ A ◁ S.split g X Y = stack (S.part X a) (S.part Y a) := S.fac ..

@[reassoc] theorem part_counit (a : S.P g A) :
    S.part (𝟙_ C) a ≫ A ◁ S.counit g = trivial A := S.fac ..

theorem split_map (g : G) {W : C} (f : X ⟶ Y) (d : Z ⟶ W) :
    S.split g X Z ≫ ((S.functor g).map f ⊗ₘ (S.functor g).map d) =
      (S.functor g).map (f ⊗ₘ d) ≫ S.split g Y W := by
  apply S.ext
  intro A a
  erw [whiskerLeft_comp,whiskerLeft_comp,S.part_split_assoc,stack_post,
    S.map_part,S.map_part,S.map_part_assoc,assoc,S.part_split,stack_pre]

@[instance_reducible] def oplax (g : G) : (S.functor g).OplaxMonoidal where
  δ := S.split g
  η := S.counit g
  δ_natural_left f Z := by
    have e := S.split_map g f (𝟙 Z)
    erw [CategoryTheory.Functor.map_id,tensorHom_id,tensorHom_id] at e
    exact e
  δ_natural_right Z f := by
    have e := S.split_map g (𝟙 Z) f
    erw [CategoryTheory.Functor.map_id,id_tensorHom,id_tensorHom] at e
    exact e
  oplax_associativity X Y Z := by
    apply S.ext
    intro A a
    simp only [whiskerLeft_comp]
    erw [S.part_split_assoc,← assoc (stack _ _),← tensorHom_id,stack_post,
      S.part_split,whiskerLeft_id,comp_id,S.map_part_assoc,assoc ((α_ X Y Z).hom ▷ A),S.part_split_assoc,
      ← id_tensorHom _ (S.split g Y Z),stack_post,S.part_split,whiskerLeft_id,comp_id]
    simp only [stack]
    monoidal
  oplax_left_unitality X := by
    apply S.ext
    intro A a
    simp only [whiskerLeft_comp]
    erw [S.map_part_assoc,assoc,S.part_split_assoc,← tensorHom_id (S.counit g),stack_post,
      S.part_counit,whiskerLeft_id,comp_id]
    unfold stack trivial
    monoidal
  oplax_right_unitality X := by
    apply S.ext
    intro A a
    simp only [whiskerLeft_comp]
    erw [S.map_part_assoc,assoc,S.part_split_assoc,← id_tensorHom _ (S.counit g),stack_post,
      S.part_counit,whiskerLeft_id,comp_id]
    unfold stack trivial
    monoidal

variable [RightRigidCategory C]

theorem cross_split (p : g * h = k) (X Y : C) (a : S.P g A) :
    S.cross p (X ⊗ Y) a ≫ A ◁ S.split k X Y =
      S.split h X Y ▷ A ≫ stack (S.cross p X a) (S.cross p Y a) := by
  apply S.seq_ext
  intro B b
  rw [← seq_post,S.seq_cross,S.part_split,seq_slide,S.part_split,
    ← stack_seq,S.seq_cross,S.seq_cross]

theorem cross_counit (p : g * h = k) (a : S.P g A) :
    S.cross p (𝟙_ C) a ≫ A ◁ S.counit k =
      S.counit h ▷ A ≫ trivial A := by
  apply S.seq_ext
  intro B b
  rw [← seq_post,S.seq_cross,S.part_counit,seq_slide,S.part_counit]
  unfold trivial seq
  monoidal

instance comonoidal : S.polyad.Comonoidal where
  oplax g := S.oplax g
  unit_one _ := by
    change S.unit _ ≫ S.counit 1 = 𝟙 _
    rw [unit,assoc,assoc,← leftUnitor_naturality,S.part_counit_assoc,trivial]
    monoidal
  unit_tensor _ X Y := by
    change S.unit _ ≫ S.split 1 X Y = S.unit X ⊗ₘ S.unit Y
    rw [unit,assoc,assoc,← leftUnitor_naturality,S.part_split_assoc,S.part_one,S.part_one]
    unfold empty stack
    rw [tensorHom_def']
    monoidal
  mul_one {i j l} g h k p := by
    change S.mul p _ ≫ S.counit k = (S.functor g).map (S.counit h) ≫ S.counit g
    apply S.ext
    intro A a
    erw [whiskerLeft_comp,whiskerLeft_comp,S.part_mul_assoc,S.cross_counit,
      S.map_part_assoc,assoc,S.part_counit]
  mul_tensor {i j l} g h k p X Y := by
    change S.mul p _ ≫ S.split k X Y = (S.functor g).map (S.split h X Y) ≫
      S.split g _ _ ≫ (S.mul p X ⊗ₘ S.mul p Y)
    apply S.ext
    intro A a
    simp only [whiskerLeft_comp]
    erw [S.part_mul_assoc,S.cross_split,S.map_part_assoc,assoc,S.part_split_assoc,
      stack_post,S.part_mul,S.part_mul]

end CatLib.GradedCentralizer
