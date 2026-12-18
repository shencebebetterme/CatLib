/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:45:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Equivariant

/-! # Strong monoidal actions and equivariantization -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad.ActionType
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C]
    {T : Polyad (fun _ : SingleObj G => C)} (t : T.ActionType)
local notation "⋆" => SingleObj.star G

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open CategoricalGroupAction

variable [MonoidalCategory C] [T.Comonoidal] (s : T.Strong)

theorem monoidal_of_delta {F H : C ⥤ C} [F.Monoidal] [H.Monoidal] (a : F ⟶ H)
    (u : a.app (𝟙_ C) ≫ η H = η F)
    (d : ∀ X Y, a.app (X ⊗ Y) ≫ δ H X Y = δ F X Y ≫ (a.app X ⊗ₘ a.app Y)) :
    a.IsMonoidal where
  unit := by
    apply (cancel_mono (η H)).mp
    rw [Category.assoc,u,ε_η,ε_η]
  tensor X Y := by
    apply (cancel_mono (δ H X Y)).mp
    rw [Category.assoc,d,μ_δ_assoc,Category.assoc,μ_δ,Category.comp_id]

@[instance_reducible] def strong (g : G) : (arrow T g).Monoidal :=
  let _ := (s (i := ⋆) (j := ⋆) g).1
  let _ := (s (i := ⋆) (j := ⋆) g).2
  Functor.Monoidal.ofOplaxMonoidal _

@[instance_reducible] def monoidalAction :
    letI := t.action
    MonoidalGroupAction G C := by
  letI := t.action
  letI m (g : G) : (act C g).Monoidal := strong s g
  refine { monoidal := m, mul_monoidal := ?_, one_monoidal := ?_ }
  · intro g h
    apply monoidal_of_delta
    · exact Comonoidal.mul_one (T := T) (i := ⋆) (j := ⋆) (k := ⋆) g h rfl
    · intro X Y
      rw [comp_δ,Category.assoc]
      exact Comonoidal.mul_tensor (T := T) (i := ⋆) (j := ⋆) (k := ⋆) g h rfl X Y
  · have e : (oneIso G C).inv.IsMonoidal := by
      apply monoidal_of_delta
      · exact Comonoidal.unit_one (T := T) ⋆
      · intro X Y
        rw [show δ (𝟭 C) X Y = 𝟙 _ by rfl,Category.id_comp]
        exact Comonoidal.unit_tensor (T := T) ⋆ X Y
    have e' : (oneIso G C).symm.hom.IsMonoidal := e
    exact inferInstanceAs (oneIso G C).symm.inv.IsMonoidal

def equivariantUnit :
    letI := t.action
    letI := t.monoidalAction s
    𝟙_ t.equivariant ≅ t.toEquivariant.obj (𝟙_ T.Module) := by
  letI := t.action
  letI := t.monoidalAction s
  refine EquivariantObject.isoMk (Iso.refl (𝟙_ C)) ?_
  intro g
  erw [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  rfl

def equivariantTensor (X Y : T.Module) :
    letI := t.action
    letI := t.monoidalAction s
    t.toEquivariant.obj X ⊗ t.toEquivariant.obj Y ≅ t.toEquivariant.obj (X ⊗ Y) := by
  letI := t.action
  letI := t.monoidalAction s
  refine EquivariantObject.isoMk (Iso.refl (X.obj ⋆ ⊗ Y.obj ⋆)) ?_
  intro g
  erw [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  rfl

/-- The equivalence of modules with equivariant objects preserves
the tensor product and tensor unit on underlying objects. -/
def equivariantCore :
    letI := t.action
    letI := t.monoidalAction s
    t.toEquivariant.CoreMonoidal := by
  letI := t.action
  letI := t.monoidalAction s
  refine {
    εIso := t.equivariantUnit s
    μIso := t.equivariantTensor s
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro X Y f Z
    apply EquivariantObject.Hom.ext
    change (f.f ⋆ ⊗ₘ 𝟙 (Z.obj ⋆)) ≫ 𝟙 _ = 𝟙 _ ≫ f.f ⋆ ▷ Z.obj ⋆
    simp
  · intro X Y Z f
    apply EquivariantObject.Hom.ext
    change (𝟙 (Z.obj ⋆) ⊗ₘ f.f ⋆) ≫ 𝟙 _ = 𝟙 _ ≫ Z.obj ⋆ ◁ f.f ⋆
    simp
  · intro X Y Z
    apply EquivariantObject.Hom.ext
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (α_ (X.obj ⋆) (Y.obj ⋆) (Z.obj ⋆)).hom =
      (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp
  · intro X
    apply EquivariantObject.Hom.ext
    change (λ_ (X.obj ⋆)).hom = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (λ_ _).hom
    simp
  · intro X
    apply EquivariantObject.Hom.ext
    change (ρ_ (X.obj ⋆)).hom = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ _).hom
    simp

end CatLib.Polyad.ActionType
