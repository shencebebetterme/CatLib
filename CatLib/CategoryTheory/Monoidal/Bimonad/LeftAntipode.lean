/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:32:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Preferred

/-! # Left antipodes and left autonomy in the convention of Bruguières–Virelizier

The paper writes the dual with evaluation D X ⊗ X ⟶ 𝟙 as a left dual.
In Mathlib this is a right dual.
-/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [RightRigidCategory C] (T : Monad C) [IsBimonad T]

/-- Equations (20) and (21) in *Hopf monads*. -/
@[ext]
structure LeftAntipode where
  app (X : C) : T.obj ((T.obj X)ᘁ) ⟶ Xᘁ
  natural {X Y : C} (f : X ⟶ Y) : T.map ((T.map f)ᘁ) ≫ app X = app Y ≫ fᘁ
  ev (X : C) :
    T.map ((T.η.app X)ᘁ ▷ X) ≫ T.map (ε_ X (Xᘁ)) ≫ η T.toFunctor =
    δ T.toFunctor ((T.obj X)ᘁ) X ≫ (T.map ((T.μ.app X)ᘁ) ≫ app (T.obj X)) ▷ T.obj X ≫
      ε_ (T.obj X) ((T.obj X)ᘁ)
  coev (X : C) :
    T.map (η_ (T.obj X) ((T.obj X)ᘁ)) ≫ δ T.toFunctor (T.obj X) ((T.obj X)ᘁ) ≫
      (T.μ.app X ⊗ₘ app X) = η T.toFunctor ≫ η_ X (Xᘁ) ≫ T.η.app X ▷ (Xᘁ)

namespace LeftAntipode
variable {T} (s : LeftAntipode T)

def action (M : T.Algebra) : T.obj (M.Aᘁ) ⟶ M.Aᘁ := T.map (M.aᘁ) ≫ s.app M.A

theorem action_free (M : T.Algebra) :
    s.action M ≫ M.aᘁ = T.map (M.aᘁ) ≫ T.map ((T.μ.app M.A)ᘁ) ≫ s.app (T.obj M.A) := by
  unfold action
  rw [Category.assoc,← s.natural,← Functor.map_comp_assoc,← Functor.map_comp_assoc,
    ← comp_rightAdjointMate,← comp_rightAdjointMate,M.assoc]

theorem compatible (M : T.Algebra) : Compatible T.toFunctor M.a (s.action M) where
  ev := by
    rw [tensorHom_def,Category.assoc,← rightAdjointMate_comp_evaluation,
      ← comp_whiskerRight_assoc,s.action_free,comp_whiskerRight,Category.assoc,
      δ_natural_left_assoc,← s.ev,← Functor.map_comp_assoc,← comp_whiskerRight,
      ← comp_rightAdjointMate,M.unit]
    simp only [Functor.id_obj,rightAdjointMate_id,id_whiskerRight,
      Functor.map_id,Category.id_comp]
  coev := by
    unfold action
    rw [← whiskerLeft_comp_tensorHom,δ_natural_right_assoc,← Functor.map_comp_assoc,
      coevaluation_comp_rightAdjointMate,Functor.map_comp,Category.assoc,← δ_natural_left_assoc,
      whiskerRight_comp_tensorHom,← M.assoc,← tensorHom_comp_whiskerRight,
      ← Category.assoc _ _ (M.a ▷ _),← Category.assoc,s.coev,Category.assoc,Category.assoc,
      ← comp_whiskerRight,M.unit]
    simp only [Functor.id_obj,id_whiskerRight,Category.comp_id]

theorem recover (X : C) :
    s.action (T.free.obj X) ≫ (T.η.app X)ᘁ = s.app X := by
  change (T.map ((T.μ.app X)ᘁ) ≫ s.app (T.obj X)) ≫ _ = _
  rw [Category.assoc,← s.natural,← Functor.map_comp_assoc,← comp_rightAdjointMate,T.right_unit]
  simp

instance : Subsingleton (LeftAntipode T) where
  allEq s t := by
    ext X
    rw [← s.recover,← t.recover,(s.compatible _).right_unique (t.compatible _)]

section
variable (c : ∀ X : C, T.obj ((T.obj X)ᘁ) ⟶ (T.obj X)ᘁ)
    (h : ∀ X, Compatible T.toFunctor (T.μ.app X) (c X))

include h in
theorem free_mul (X : C) :
    T.map ((T.μ.app X)ᘁ) ≫ c (T.obj X) ≫ (T.η.app (T.obj X))ᘁ = c X := by
  let f : T.free.obj (T.obj X) ⟶ T.free.obj X := ⟨T.μ.app X,T.assoc X⟩
  have eq : T.map ((T.μ.app X)ᘁ) ≫ c (T.obj X) = c X ≫ (T.μ.app X)ᘁ :=
    Compatible.right_natural (M := T.free.obj (T.obj X)) (N := T.free.obj X)
      (h _) (h _) f
  rw [← Category.assoc,eq,Category.assoc,← comp_rightAdjointMate,T.left_unit]
  simp

/-- Dualizability of free algebras alone suffices. -/
def ofFree : LeftAntipode T where
  app X := c X ≫ (T.η.app X)ᘁ
  natural {X Y} f := by
    have eq : T.map ((T.map f)ᘁ) ≫ c X = c Y ≫ (T.map f)ᘁ :=
      Compatible.right_natural (M := T.free.obj X) (N := T.free.obj Y)
        (h _) (h _) (T.free.map f)
    rw [← Category.assoc,eq,Category.assoc,Category.assoc,← comp_rightAdjointMate,
      ← comp_rightAdjointMate,T.unit_naturality]
  ev X := by
    let i : X ⟶ T.obj X := T.η.app X
    change T.map (iᘁ ▷ X) ≫ _ = _
    rw [free_mul c h,← Functor.map_comp_assoc,rightAdjointMate_comp_evaluation,
      Functor.map_comp,Category.assoc,(h X).ev,← δ_natural_right_assoc,
      whiskerLeft_comp_tensorHom_assoc]
    simp [i]
  coev X := by
    rw [← tensorHom_comp_whiskerLeft,← Category.assoc _ _ (T.obj X ◁ _),← Category.assoc,
      (h X).coev,Category.assoc,coevaluation_comp_rightAdjointMate]

end

include s in
theorem rigid : Nonempty (RightRigidCategory T.Algebra) := by
  have d (M : T.Algebra) : Nonempty (HasRightDual M) :=
    (Compatible.right_iff M).mpr ⟨s.action M,s.compatible M,fun _ k =>
      k.right_unique (s.compatible M)⟩
  exact ⟨{rightDual := fun M => (d M).some}⟩

variable (T)
theorem iff_free : Nonempty (LeftAntipode T) ↔ ∀ X, Nonempty (HasRightDual (T.free.obj X)) := by
  constructor
  · rintro ⟨s⟩ X
    obtain ⟨d⟩ := s.rigid
    exact ⟨d.rightDual _⟩
  · intro d
    have e (X : C) : ∃ c : T.obj ((T.obj X)ᘁ) ⟶ (T.obj X)ᘁ,
        Compatible T.toFunctor (T.μ.app X) c :=
      ((Compatible.right_iff (T.free.obj X)).mp (d X)).exists
    choose c h using e
    exact ⟨ofFree c h⟩

/-- Theorem 3.8(a). -/
theorem iff_rigid : Nonempty (LeftAntipode T) ↔ Nonempty (RightRigidCategory T.Algebra) :=
  ⟨fun ⟨s⟩ => s.rigid,fun ⟨d⟩ => (iff_free T).mpr fun X => ⟨d.rightDual (T.free.obj X)⟩⟩

end LeftAntipode
end CatLib.Bimonad
