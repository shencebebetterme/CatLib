/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:09:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParityModule
public import CatLib.TensorCategory.Semisimple.UnitDecomposition

/-! # Factoring an oplax tensor inclusion through its unit block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking
open CategoryTheory MonoidalCategory Limits BlockMorita LocalBlock
open Functor.OplaxMonoidal
open scoped CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096


variable {C A : Type*} [Category* C] [Category* A]
    [FusionCategory ℂ C] [MultifusionCategory ℂ A]
    (F : C ⥤ A) [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful] [F.OplaxMonoidal]

omit [F.OplaxMonoidal] in
theorem simple_image (X : C) [Simple X] : Simple (F.obj X) := by
  let e := LinearEquiv.ofBijective (F.mapLinearMap ℂ (X := X) (Y := X))
    ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective X X)
  exact (IsMultifusionCategory.semisimple (k := ℂ) (F.obj X)).simple_of_end_finrank_one ℂ
    (e.finrank_eq.symm.trans (finrank_endomorphism_simple_eq_one ℂ X))

omit [F.OplaxMonoidal] in
theorem simple_unit : Simple (F.obj (𝟙_ C)) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  exact simple_image F _

/-- The oplax counit exhibits the simple image of the unit as a summand. -/
def support : Retract (F.obj (𝟙_ C)) (𝟙_ A) := by
  let := simple_unit F
  have nz : η F ≠ 0 := by
    intro h
    apply id_nonzero (F.obj (𝟙_ C))
    rw [← (λ_ (F.obj (𝟙_ C))).inv_hom_id, left_unitality F (𝟙_ C),h]
    simp
  let := mono_of_nonzero_from_simple nz
  let := MultiringCategory.isSplitMono_simple_unit_subobject ℂ (η F)
  exact ⟨η F,retraction (η F),by simp⟩

variable (h : ∀ X, block (support F) (support F) (F.obj X))

abbrev diagonal := (block (support F) (support F)).lift F h

local notation "u" => support F
local notation "P" => block (support F) (support F)

variable [Simple (F.obj (𝟙_ C))]

@[instance_reducible] def liftOplax : (diagonal F h).OplaxMonoidal where
  η := 𝟙 (𝟙_ (Block (u) (u)))
  δ X Y := (P).homMk (δ F X Y)
  δ_natural_left f Z := (P).hom_ext (δ_natural_left F f Z)
  δ_natural_right Z f := (P).hom_ext (δ_natural_right F Z f)
  oplax_associativity X Y Z := (P).hom_ext (associativity F X Y Z)
  oplax_left_unitality X := by
    apply (P).hom_ext
    let T := (diagonal F h).obj X
    change (rowIso (u) (u) T).inv =
      F.map (λ_ X).inv ≫ δ F _ X ≫ 𝟙 (F.obj (𝟙_ C)) ▷ F.obj X
    rw [id_whiskerRight,Category.comp_id]
    apply (cancel_mono (rowIso (u) (u) T).hom).mp
    rw [Iso.inv_hom_id,rowIso_hom,Category.assoc]
    change _ = _ ≫ _ ≫ η F ▷ F.obj X ≫ (λ_ (F.obj X)).hom
    rw [← Category.assoc (δ F _ _),← Category.assoc,← left_unitality,Iso.inv_hom_id]
  oplax_right_unitality X := by
    apply (P).hom_ext
    let T := (diagonal F h).obj X
    let R := columnIso (u) ⟨T.obj,T.property.2⟩
    change R.inv = F.map (ρ_ X).inv ≫ δ F X _ ≫ F.obj X ◁ 𝟙 (F.obj (𝟙_ C))
    rw [whiskerLeft_id,Category.comp_id]
    apply (cancel_mono R.hom).mp
    rw [Iso.inv_hom_id,show R.hom = F.obj X ◁ η F ≫ (ρ_ (F.obj X)).hom from rfl,Category.assoc]
    rw [← Category.assoc (δ F _ _),← Category.assoc,← right_unitality,Iso.inv_hom_id]

@[instance_reducible] def liftMonoidal [∀ X Y, IsIso (δ F X Y)] :
    (diagonal F h).Monoidal := by
  let := liftOplax F h
  let : IsIso (η (diagonal F h)) := inferInstanceAs (IsIso (𝟙 (𝟙_ (Block (u) (u)))))
  let : ∀ X Y, IsIso (δ (diagonal F h) X Y) :=
    fun X Y => by
      let e : (diagonal F h).obj (X ⊗ Y) ≅ (diagonal F h).obj X ⊗ (diagonal F h).obj Y :=
        (P).isoMk (asIso (δ F X Y))
      exact e.isIso_hom
  exact Functor.Monoidal.ofOplaxMonoidal _

end CatLib.Frobenius.Linking
