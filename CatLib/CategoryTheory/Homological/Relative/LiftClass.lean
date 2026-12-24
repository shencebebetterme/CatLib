/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:44:19 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Postcomp
public import CatLib.CategoryTheory.Homological.Relative.AllowableExact

/-! # Lifting classes through an allowable epimorphism

Relative projectivity allows a cocycle representing a lift to be
adjusted by a boundary so it maps to the specified representative.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {X Y Z : C} {i : X ⟶ Y} {q : Y ⟶ Z}

namespace AllowableExact
open Augmented
variable (h : AllowableExact U i q) (k : Type*) [CommRing k] [Linear k C]
  {P : Augmented C} (r : P.Resolves U) (n : ℕ)
local notation "H" => fun N n => HomologicalComplex.homology (P.complex k N) n

include h r

theorem lift_boundary {g : P.obj (n+1) ⟶ Z} (hg : P.Boundary n g) :
    ∃ b : P.obj (n+1) ⟶ Y, P.Boundary n b ∧ b ≫ q = g := by
  cases n with
  | zero =>
    rw [P.boundary_zero] at hg
    exact ⟨0, (P.boundary_zero _).mpr rfl, by rw [zero_comp, hg]⟩
  | succ n =>
    let := h.split
    obtain ⟨t, rfl⟩ := (P.boundary_succ _ _).mp hg
    obtain ⟨b, hb⟩ := r.projective n q t
    exact ⟨P.d (n+1) ≫ b, (P.boundary_succ _ _).mpr ⟨b, rfl⟩, by rw [assoc, hb]⟩

theorem lift_class (x : H Y n) (g : P.cocycles k Z n)
    (hx : P.postClass k q n x = P.classOf k Z n g) :
    ∃ f : P.cocycles k Y n, P.classOf k Y n f = x ∧ f.val ≫ q = g.val := by
  obtain ⟨f, rfl⟩ := P.classOf_surjective k Y n x
  rw [postClass_apply, classOf_eq] at hx
  obtain ⟨b, hb, e⟩ := h.lift_boundary r n hx
  let t : P.cocycles k Y n := ⟨f.val - b, by
    change P.d (n+1) ≫ (f.val - b) = 0
    rw [Preadditive.comp_sub, closed, P.boundary_isClosed hb, sub_self]⟩
  refine ⟨t, Eq.symm ?_, ?_⟩
  · rw [classOf_eq]
    change P.Boundary n (f.val - (f.val - b))
    rwa [sub_sub_cancel]
  · change (f.val - b) ≫ q = _
    change b ≫ q = f.val ≫ q - g.val at e
    rw [Preadditive.sub_comp, e, sub_sub_cancel]

theorem exact_post :
    Function.Exact (P.postClass k i n) (P.postClass k q n) := by
  intro x
  constructor
  · intro hx
    obtain ⟨f, rfl, hf⟩ := h.lift_class k r n x 0 (by rw [hx, map_zero])
    let := h.mono
    let g : P.cocycles k X n := ⟨h.lift f.val hf, by
      change P.d (n+1) ≫ h.lift f.val hf = 0
      rw [← cancel_mono i, assoc, lift_i, closed, zero_comp]⟩
    exact ⟨P.classOf k X n g, by
      rw [postClass_apply]
      exact congrArg _ (Subtype.ext (h.lift_i _ _))⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := P.classOf_surjective k X n y
    rw [postClass_apply, postClass_apply, ← map_zero (P.classOf k Z n)]
    apply congrArg _
    apply Subtype.ext
    change (f.val ≫ i) ≫ q = 0
    rw [assoc, h.zero, comp_zero]

end AllowableExact

end CatLib
