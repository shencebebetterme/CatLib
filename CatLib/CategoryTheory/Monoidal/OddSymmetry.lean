/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:06:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OddCrossing

/-! # Testing an odd crossing on simple objects and pulling it back -/

@[expose] public section
noncomputable section
namespace CatLib.OddCrossing
open CategoryTheory MonoidalCategory BraidedCategory Category
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

def Symmetrizable (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∃ (n : ℕ) (s : SymmetricCategory C), ∀ X Y : C, (s.braiding X Y).hom = (cross X Y n).hom

theorem of_faithful {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Faithful] (h : Symmetrizable D) : Symmetrizable C := by
  obtain ⟨n,s,t⟩ := h
  let b := fun X Y : C => cross X Y n
  have w (X Y : C) : μ F X Y ≫ F.map (b X Y).hom =
      (s.braiding (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by rw [t]; exact map F X Y n
  let u := @BraidedCategory.ofFaithful C D _ _ _ _ F _ _ s.toBraidedCategory b w
  let _ : BraidedCategory D := s.toBraidedCategory
  let _ : BraidedCategory C := u
  let g : @Functor.Braided C _ _ u D _ _ s.toBraidedCategory F :=
    { (inferInstance : F.Monoidal) with braided := w }
  exact ⟨n,@SymmetricCategory.ofFaithful C D _ _ _ _ u s F g inferInstance,fun _ _ => rfl⟩

@[reassoc] theorem natural_whisker {X Y Z U V W : C}
    (f : X ⟶ U) (g : Y ⟶ V) (h : Z ⟶ W) (n : ℕ) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (cross U V n).hom ▷ W =
      (cross X Y n).hom ▷ Z ≫ ((g ⊗ₘ f) ⊗ₘ h) := by
  rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    natural,comp_id,id_comp]

@[reassoc] theorem whisker_natural {X Y Z U V W : C}
    (f : X ⟶ U) (g : Y ⟶ V) (h : Z ⟶ W) (n : ℕ) :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ U ◁ (cross V W n).hom =
      X ◁ (cross Y Z n).hom ≫ (f ⊗ₘ (h ⊗ₘ g)) := by
  rw [← id_tensorHom,← id_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
    natural,comp_id,id_comp]

variable [Abelian C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
    [MonoidalLinear k C] (ss : ∀ X : C, IsFiniteSemisimple X)

include ss in
theorem of_simples (n : ℕ)
    (p : ∀ i j : SimpleClass C, ∃ r : kˣ, ScalarMonodromy r i.rep j.rep ∧ r^(2*n+1) = 1) :
    Symmetrizable C := by
  refine ⟨n,symmetry n ?_ ?_,fun _ _ => rfl⟩
  · intro X Y
    apply Semisimple.map_ext_simple (tensorRight Y) (ss X)
    intro i f
    apply Semisimple.map_ext_simple (tensorLeft i.rep) (ss Y)
    intro j g
    obtain ⟨r,w,e⟩ := p i j
    change i.rep ◁ g ≫ f ▷ Y ≫ _ = i.rep ◁ g ≫ f ▷ Y ≫ _
    rw [← assoc,← tensorHom_def',natural_assoc,natural,← assoc,involutive n w e,id_comp,comp_id,tensorHom_def']
  · intro X Y Z
    apply Semisimple.map_ext_simple (tensorRight Y ⋙ tensorRight Z) (ss X)
    intro i f
    apply Semisimple.map_ext_simple (tensorLeft i.rep ⋙ tensorRight Z) (ss Y)
    intro j g
    apply Semisimple.map_ext_simple (tensorLeft (i.rep ⊗ j.rep)) (ss Z)
    intro l h
    obtain ⟨r,w,_⟩ := p i j
    obtain ⟨s,e,_⟩ := p i l
    change (i.rep ⊗ j.rep) ◁ h ≫ (i.rep ◁ g) ▷ Z ≫ (f ▷ Y) ▷ Z ≫ _ =
      (i.rep ⊗ j.rep) ◁ h ≫ (i.rep ◁ g) ▷ Z ≫ (f ▷ Y) ▷ Z ≫ _
    rw [← comp_whiskerRight_assoc,← tensorHom_def',← tensorHom_def'_assoc,
      ← comp_whiskerRight_assoc,← tensorHom_def',← tensorHom_def'_assoc]
    rw [associator_naturality_assoc,natural_assoc,associator_naturality,natural_whisker_assoc,
      associator_naturality_assoc,whisker_natural]
    simpa only [assoc] using congrArg (· ≫ (g ⊗ₘ (h ⊗ₘ f))) (forward n w e)

end CatLib.OddCrossing
