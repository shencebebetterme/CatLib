/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:16:00 +08:00
-/
module

public import CatLib.TensorCategory.Center.PositiveActionOnClasses

/-! # Transport with coefficients in the negative section -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "N" => reverseBraided (A := C)
variable {K : Center C ⥤ Center C} [K.Monoidal] (e : reverseBraided (A := C) ⋙ K ≅ reverseBraided (A := C))
    {Z W U : Center C} {A B : C}

/-- Move a morphism through K, keeping its last factor in the negative
section fixed by the chosen trivialization. -/
def move (f : Z ⟶ W ⊗ (N).obj A) : K.obj Z ⟶ K.obj W ⊗ (N).obj A :=
  K.map f ≫ δ K _ _ ≫ K.obj W ◁ e.hom.app A

theorem move_coeff (f : Z ⟶ W ⊗ (N).obj A) (g : A ⟶ B) :
    move e (f ≫ W ◁ (N).map g) = move e f ≫ K.obj W ◁ (N).map g := by
  have w : K.map ((N).map g) ≫ e.hom.app B = e.hom.app A ≫ (N).map g := e.hom.naturality g
  unfold move
  rw [K.map_comp,Category.assoc,← δ_natural_right_assoc,← whiskerLeft_comp,w,
    whiskerLeft_comp,Category.assoc,Category.assoc]

variable [he : NatTrans.IsMonoidal e.hom]

theorem fixed_tensor (A B : C) :
    δ K ((N).obj A) ((N).obj B) ≫ (e.hom.app A ⊗ₘ e.hom.app B) ≫ μ (N) A B =
      K.map (μ (N) A B) ≫ e.hom.app (A ⊗ B) := by
  apply (cancel_epi (μ K _ _)).mp
  rw [Functor.Monoidal.μ_δ_assoc,← Category.assoc]
  exact (he.tensor A B).symm

theorem fixed_unit :
    K.map (ε (N)) ≫ e.hom.app (𝟙_ C) = η K ≫ ε (N) := by
  apply (cancel_epi (ε K)).mp
  rw [Functor.Monoidal.ε_η_assoc,← Category.assoc]
  exact he.unit

theorem move_plain (f : Z ⟶ W) :
    move e (f ≫ (ρ_ W).inv ≫ W ◁ ε (N)) =
      K.map f ≫ (ρ_ (K.obj W)).inv ≫ K.obj W ◁ ε (N) := by
  unfold move
  rw [K.map_comp,K.map_comp,Category.assoc,Category.assoc,← δ_natural_right_assoc,
    ← whiskerLeft_comp,fixed_unit,whiskerLeft_comp,Functor.OplaxMonoidal.right_unitality,
    Category.assoc,Category.assoc]

theorem move_comp (f : Z ⟶ W ⊗ (N).obj A) (g : W ⟶ U ⊗ (N).obj B) :
    move e (f ≫ g ▷ (N).obj A ≫ (α_ _ _ _).hom ≫ U ◁ μ (N) B A) =
      move e f ≫ move e g ▷ (N).obj A ≫ (α_ _ _ _).hom ≫ K.obj U ◁ μ (N) B A := by
  unfold move
  simp only [K.map_comp,comp_whiskerRight,Category.assoc]
  rw [← δ_natural_right_assoc,← whiskerLeft_comp,← fixed_tensor,
    whiskerLeft_comp,← Functor.OplaxMonoidal.associativity_assoc,← δ_natural_left_assoc,
    whisker_exchange_assoc,whisker_exchange_assoc,whisker_exchange_assoc,
    associator_naturality_right_assoc,associator_naturality_middle_assoc,MonoidalCategory.tensorHom_def,
    whiskerLeft_comp,whiskerLeft_comp,Category.assoc]

omit [NatTrans.IsMonoidal e.hom] in
theorem move_left (X : Center C) (f : Z ⟶ W ⊗ (N).obj A) :
    move e (X ◁ f ≫ (α_ X W ((N).obj A)).inv) ≫ δ K X W ▷ (N).obj A =
      δ K X Z ≫ K.obj X ◁ move e f ≫ (α_ _ _ _).inv := by
  unfold move
  rw [K.map_comp,Category.assoc,Category.assoc,Category.assoc,whisker_exchange,
    ← Functor.OplaxMonoidal.associativity_inv_assoc,← δ_natural_right_assoc,
    ← associator_inv_naturality_right,whiskerLeft_comp,whiskerLeft_comp,
    Category.assoc,Category.assoc]
end CatLib.SectionTransport
