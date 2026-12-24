/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:53:14 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.NaturalOne
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The first differential as the derivation equation
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D}

open Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] [F.Monoidal] [Preadditive D] [MonoidalPreadditive D]
  (k : Type*) [CommRing k] [Linear k D] [MonoidalLinear k D]

local notation "J" => 𝟙_ (RelativeCenter F)

omit [Preadditive D] [MonoidalPreadditive D] in
theorem unit_cross (X : C) :
    (((J).2.β X).hom) = (λ_ (F.obj X)).hom ≫ (ρ_ _).inv := rfl

theorem naturalOne_coboundary (a : F ⟶ F) (X Y : C) :
    differential (J) (J) (naturalOne k a).val (X, Y, PUnit.unit) =
      (λ_ (F.obj X)).hom ▷ F.obj Y ≫
        (F.obj X ◁ a.app Y - (μ F X Y ≫ a.app (X ⊗ Y) ≫ δ F X Y - a.app X ▷ F.obj Y)) ≫
        (λ_ (F.obj X)).inv ▷ F.obj Y ≫ (ρ_ _).inv := by
  simp only [differential, remaining, prepend, change, atHead, unit_cross,
    naturalOne, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.sub_comp, Preadditive.comp_sub]
  refine congrArg₂ Sub.sub ?_ (congrArg₂ Sub.sub ?_ ?_) <;> monoidal

theorem naturalOne_closed_iff (a : F ⟶ F) :
    differential (J) (J) (naturalOne k a).val = 0 ↔
      ∀ X Y, (a.app X ▷ F.obj Y + F.obj X ◁ a.app Y) ≫ μ F X Y =
        μ F X Y ≫ a.app (X ⊗ Y) := by
  have eq (X Y : C) : differential (J) (J) (naturalOne k a).val (X, Y, PUnit.unit) = 0 ↔
      (a.app X ▷ F.obj Y + F.obj X ◁ a.app Y) ≫ μ F X Y = μ F X Y ≫ a.app (X ⊗ Y) := by
    rw [naturalOne_coboundary, comp_eq_zero_iff_of_epi, comp_eq_zero_iff_of_mono, sub_eq_zero, eq_sub_iff_add_eq,
      add_comm, ← cancel_mono (μ F X Y), assoc, assoc, Functor.Monoidal.δ_μ, comp_id]
  refine ⟨fun h X Y => (eq X Y).mp (congrFun h _), fun h => ?_⟩
  funext ⟨X, Y, u⟩
  exact (eq X Y).mpr (h X Y)

variable [LeftRigidCategory C] [RightRigidCategory D] (p : HopfDouble.Relative F)

theorem naturalOne_mem_cycles (a : F ⟶ F) :
    naturalOne k a ∈ cycles k p (J) (J) 1 ↔ a ∈ LinearMap.ker (d₁ F k) := by
  rw [mem_cycles, naturalOne_closed_iff, LinearMap.mem_ker]
  constructor
  · intro h
    ext X Y
    rw [d₁_app, h, sub_self]
    rfl
  · intro h X Y
    rw [← sub_eq_zero, ← d₁_app F k, h]
    rfl

/-- DY one-cocycles with unit coefficients are exactly F-derivations. -/
def derivationEquiv : LinearMap.ker (d₁ F k) ≃ₗ[k] cycles k p (J) (J) 1 :=
  (LinearEquiv.ofBijective _ (naturalOne_bijective k (F := F))).ofSubmodules _ _ (by
    ext t
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (naturalOne_mem_cycles k p a).mpr ha
    · intro ht
      obtain ⟨a, rfl⟩ := (naturalOne_bijective k).surjective t
      exact ⟨a, (naturalOne_mem_cycles k p a).mp ht, rfl⟩)

end CatLib.DavydovYetter.Bar
