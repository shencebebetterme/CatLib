/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:45:26 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.PostConnect

/-! # A second long exact sequence in relative cohomology

The resolution in the first argument is arbitrary. Its projectivity
is used to lift cochains through the allowable epimorphism.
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
open Bar
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (h : AllowableExact U i q) (k : Type*) [CommRing k] [Linear k C]
  {P : Augmented C} (r : P.Resolves U) (n : ℕ)
local notation "H" => fun N n => HomologicalComplex.homology (P.complex k N) n
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a

theorem exists_postConnect (t : P.cocycles k Z n) :
    ∃ (b : P.obj (n+1) ⟶ Y) (f : P.cocycles k X (n+1)),
      b ≫ q = t.val ∧ f.val ≫ i = P.d (n+1) ≫ b ∧
      h.postConnect a k r n (P.classOf k Z n t) = P.classOf k X (n+1) f := by
  have := h.split
  have := h.mono
  obtain ⟨b, hb⟩ := r.projective n q t.val
  let f : P.cocycles k X (n+1) :=
    ⟨h.lift (P.d (n+1) ≫ b) (by rw [assoc, hb, closed]), by
      change P.d (n+2) ≫ h.lift _ _ = 0
      rw [← cancel_mono i, assoc, lift_i, ← assoc, P.square, zero_comp, zero_comp]⟩
  exact ⟨b, f, hb, h.lift_i _ _, h.postConnect_class a k r n t b hb f (h.lift_i _ _)⟩

theorem exact_postConnect :
    Function.Exact (P.postClass k q n) (h.postConnect a k r n) := by
  intro x
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := P.classOf_surjective k Z n x
    obtain ⟨b, f, hb, hf, e⟩ := h.exists_postConnect a k r n t
    rw [e, classOf_eq_zero, boundary_succ] at hx
    obtain ⟨u, hu⟩ := hx
    let y : P.cocycles k Y n := ⟨b - u ≫ i, by
      change P.d (n+1) ≫ (b - u ≫ i) = 0
      rw [Preadditive.comp_sub, ← assoc, hu, hf, sub_self]⟩
    refine ⟨P.classOf k Y n y, ?_⟩
    rw [postClass_apply]
    apply congrArg _
    apply Subtype.ext
    change (b - u ≫ i) ≫ q = _
    rw [Preadditive.sub_comp, hb, assoc, h.zero, comp_zero, sub_zero]
  · rintro ⟨y, rfl⟩
    obtain ⟨f, rfl⟩ := P.classOf_surjective k Y n y
    rw [postClass_apply, h.postConnect_class a k r n _ f.val rfl 0, map_zero]
    exact (zero_comp : (0 : P.obj (n+2) ⟶ X) ≫ i = 0).trans (P.closed _ _ _ f).symm

theorem postConnect_exact :
    Function.Exact (h.postConnect a k r n) (P.postClass k i (n+1)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨f, rfl⟩ := P.classOf_surjective k X (n+1) x
    rw [postClass_apply, classOf_eq_zero, boundary_succ] at hx
    obtain ⟨b, hb⟩ := hx
    change P.d (n+1) ≫ b = f.val ≫ i at hb
    let t : P.cocycles k Z n := ⟨b ≫ q, by
      change P.d (n+1) ≫ b ≫ q = 0
      rw [← assoc, hb, assoc, h.zero, comp_zero]⟩
    exact ⟨P.classOf k Z n t, h.postConnect_class a k r n t b rfl f hb.symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨t, rfl⟩ := P.classOf_surjective k Z n y
    obtain ⟨b, f, _, hf, e⟩ := h.exists_postConnect a k r n t
    rw [e, postClass_apply, classOf_eq_zero, boundary_succ]
    exact ⟨b, hf.symm⟩

theorem post_long_exact :
    Function.Injective (P.postClass k i 0) ∧
    (∀ n, Function.Exact (P.postClass k i n) (P.postClass k q n)) ∧
    (∀ n, Function.Exact (P.postClass k q n) (h.postConnect a k r n)) ∧
    ∀ n, Function.Exact (h.postConnect a k r n) (P.postClass k i (n+1)) := by
  refine ⟨?_, h.exact_post k r, h.exact_postConnect a k r, h.postConnect_exact a k r⟩
  let := h.mono
  intro x y he
  obtain ⟨f, rfl⟩ := P.classOf_surjective k X 0 x
  obtain ⟨g, rfl⟩ := P.classOf_surjective k X 0 y
  rw [postClass_apply, postClass_apply, classOf_eq, boundary_zero, sub_eq_zero] at he
  exact congrArg _ (Subtype.ext ((cancel_mono i).mp he))

end AllowableExact

end CatLib
