/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:34:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Preferred

/-! # Right antipodes and right autonomy in the convention of Bruguières–Virelizier

Mathlib uses left duals for evaluation X ⊗ D X ⟶ 𝟙.
-/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [LeftRigidCategory C] (T : Monad C) [IsBimonad T]

/-- Equations (22) and (23) in *Hopf monads*. -/
@[ext]
structure RightAntipode where
  app (X : C) : T.obj (ᘁ(T.obj X)) ⟶ ᘁX
  natural {X Y : C} (f : X ⟶ Y) : T.map (ᘁ(T.map f)) ≫ app X = app Y ≫ ᘁf
  ev (X : C) :
    T.map (X ◁ ᘁ(T.η.app X)) ≫ T.map (ε_ (ᘁX) X) ≫ η T.toFunctor =
    δ T.toFunctor X (ᘁ(T.obj X)) ≫ T.obj X ◁ (T.map (ᘁ(T.μ.app X)) ≫ app (T.obj X)) ≫
      ε_ (ᘁ(T.obj X)) (T.obj X)
  coev (X : C) :
    T.map (η_ (ᘁ(T.obj X)) (T.obj X)) ≫ δ T.toFunctor (ᘁ(T.obj X)) (T.obj X) ≫
      (app X ⊗ₘ T.μ.app X) = η T.toFunctor ≫ η_ (ᘁX) X ≫ (ᘁX) ◁ T.η.app X

namespace RightAntipode
variable {T} (s : RightAntipode T)

def action (M : T.Algebra) : T.obj (ᘁM.A) ⟶ ᘁM.A := T.map (ᘁM.a) ≫ s.app M.A

theorem action_free (M : T.Algebra) :
    s.action M ≫ (ᘁM.a) = T.map (ᘁM.a) ≫ T.map (ᘁ(T.μ.app M.A)) ≫ s.app (T.obj M.A) := by
  unfold action
  rw [Category.assoc,← s.natural,← Functor.map_comp_assoc,← Functor.map_comp_assoc,
    ← comp_leftAdjointMate,← comp_leftAdjointMate,M.assoc]

theorem compatible (M : T.Algebra) : Compatible T.toFunctor (s.action M) M.a where
  ev := by
    rw [tensorHom_def',Category.assoc,← leftAdjointMate_comp_evaluation,
      ← whiskerLeft_comp_assoc,s.action_free,whiskerLeft_comp,Category.assoc,
      δ_natural_right_assoc,← s.ev,← Functor.map_comp_assoc,← whiskerLeft_comp,
      ← comp_leftAdjointMate,M.unit]
    simp only [Functor.id_obj,leftAdjointMate_id,whiskerLeft_id,
      Functor.map_id,Category.id_comp]
  coev := by
    unfold action
    rw [← whiskerRight_comp_tensorHom,δ_natural_left_assoc,← Functor.map_comp_assoc,
      coevaluation_comp_leftAdjointMate,Functor.map_comp,Category.assoc,← δ_natural_right_assoc,
      whiskerLeft_comp_tensorHom,← M.assoc,← tensorHom_comp_whiskerLeft,
      ← Category.assoc _ _ (_ ◁ M.a),← Category.assoc,s.coev,Category.assoc,Category.assoc,
      ← whiskerLeft_comp,M.unit]
    simp only [whiskerLeft_id,Category.comp_id]

theorem recover (X : C) :
    s.action (T.free.obj X) ≫ (ᘁ(T.η.app X)) = s.app X := by
  change (T.map (ᘁ(T.μ.app X)) ≫ s.app (T.obj X)) ≫ _ = _
  rw [Category.assoc,← s.natural,← Functor.map_comp_assoc,← comp_leftAdjointMate,T.right_unit]
  simp

instance : Subsingleton (RightAntipode T) where
  allEq s t := by
    ext X
    rw [← s.recover,← t.recover,(s.compatible _).left_unique (t.compatible _)]

section
variable (c : ∀ X : C, T.obj (ᘁ(T.obj X)) ⟶ ᘁ(T.obj X))
    (h : ∀ X, Compatible T.toFunctor (c X) (T.μ.app X))

include h in
theorem free_mul (X : C) :
    T.map (ᘁ(T.μ.app X)) ≫ c (T.obj X) ≫ (ᘁ(T.η.app (T.obj X))) = c X := by
  let f : T.free.obj (T.obj X) ⟶ T.free.obj X := ⟨T.μ.app X,T.assoc X⟩
  have eq : T.map (ᘁ(T.μ.app X)) ≫ c (T.obj X) = c X ≫ ᘁ(T.μ.app X) :=
    Compatible.left_natural (M := T.free.obj (T.obj X)) (N := T.free.obj X)
      (h _) (h _) f
  rw [← Category.assoc,eq,Category.assoc,← comp_leftAdjointMate,T.left_unit]
  simp

/-- Dualizability of free algebras alone suffices. -/
def ofFree : RightAntipode T where
  app X := c X ≫ ᘁ(T.η.app X)
  natural {X Y} f := by
    have eq : T.map (ᘁ(T.map f)) ≫ c X = c Y ≫ ᘁ(T.map f) :=
      Compatible.left_natural (M := T.free.obj X) (N := T.free.obj Y)
        (h _) (h _) (T.free.map f)
    rw [← Category.assoc,eq,Category.assoc,Category.assoc,← comp_leftAdjointMate,
      ← comp_leftAdjointMate,T.unit_naturality]
  ev X := by
    let i : X ⟶ T.obj X := T.η.app X
    change T.map (X ◁ ᘁi) ≫ _ = _
    rw [free_mul c h,← Functor.map_comp_assoc,leftAdjointMate_comp_evaluation,
      Functor.map_comp,Category.assoc,(h X).ev,← δ_natural_left_assoc,
      whiskerRight_comp_tensorHom_assoc]
    simp [i]
  coev X := by
    rw [← tensorHom_comp_whiskerRight,← Category.assoc _ _ (_ ▷ T.obj X),← Category.assoc,
      (h X).coev,Category.assoc,coevaluation_comp_leftAdjointMate]

end

include s in
theorem rigid : Nonempty (LeftRigidCategory T.Algebra) := by
  have d (M : T.Algebra) : Nonempty (HasLeftDual M) :=
    (Compatible.left_iff M).mpr ⟨s.action M,s.compatible M,fun _ k =>
      k.left_unique (s.compatible M)⟩
  exact ⟨{leftDual := fun M => (d M).some}⟩

variable (T)
theorem iff_free : Nonempty (RightAntipode T) ↔ ∀ X, Nonempty (HasLeftDual (T.free.obj X)) := by
  constructor
  · rintro ⟨s⟩ X
    obtain ⟨d⟩ := s.rigid
    exact ⟨d.leftDual _⟩
  · intro d
    have e (X : C) : ∃ c : T.obj (ᘁ(T.obj X)) ⟶ ᘁ(T.obj X),
        Compatible T.toFunctor c (T.μ.app X) :=
      ((Compatible.left_iff (T.free.obj X)).mp (d X)).exists
    choose c h using e
    exact ⟨ofFree c h⟩

/-- Theorem 3.8(b). -/
theorem iff_rigid : Nonempty (RightAntipode T) ↔ Nonempty (LeftRigidCategory T.Algebra) :=
  ⟨fun ⟨s⟩ => s.rigid,fun ⟨d⟩ => (iff_free T).mpr fun X => ⟨d.leftDual (T.free.obj X)⟩⟩

end RightAntipode
end CatLib.Bimonad
