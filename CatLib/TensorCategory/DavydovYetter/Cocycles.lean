/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:36:02 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Complex
public import CatLib.CategoryTheory.Homological.Bar.LiftClass
public import CatLib.CategoryTheory.Homological.Bar.Cocycle
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Comparison on cocycles and on representatives of cohomology classes
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (n : ℕ)

/-- Concrete cocycles in the conventional complex. -/
abbrev cycles := CochainOf.cycles (d k p A B) n

theorem mem_cycles (t : term k A B n) :
    t ∈ cycles k p A B n ↔ differential A B t.val = 0 := by
  change d k p A B n t = 0 ↔ _
  rw [← d_apply]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

theorem d_comparison (f : source p n A ⟶ B) :
    d k p A B n (comparison k p n A B f) =
      comparison k p (n+1) A B (CatLib.Bar.d (G).ε (n+1) A ≫ f) := by
  apply Subtype.ext
  rw [d_apply, comparison_apply, comparison_apply, read_d]

theorem mem_cycles_iff (f : source p n A ⟶ B) :
    comparison k p n A B f ∈ cycles k p A B n ↔
      f ∈ (R A).cocycles k B n := by
  change d k p A B n (comparison k p n A B f) = 0 ↔ CatLib.Bar.d (G).ε (n+1) A ≫ f = 0
  rw [d_comparison, EmbeddingLike.map_eq_zero_iff]

/-- The cochain comparison restricts to a linear equivalence of cocycles. -/
def cyclesEquiv : (R A).cocycles k B n ≃ₗ[k] cycles k p A B n :=
  (comparison k p n A B).ofSubmodules _ _ (by
    ext t
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (mem_cycles_iff k p A B n f).mpr hf
    · intro ht
      obtain ⟨f, rfl⟩ := (comparison k p n A B).surjective t
      exact ⟨f, (mem_cycles_iff k p A B n f).mp ht, rfl⟩)

theorem cyclesEquiv_apply (f : (R A).cocycles k B n) :
    (cyclesEquiv k p A B n f).val.val = read p n A B f.val := rfl

theorem square :
    d k p A B n ≫ d k p A B (n+1) = 0 :=
  ModuleTransport.differential_sq.{u,v} (V := term k A B) ((R A).differential k B)
    ((R A).differential_sq k B) (fun j => comparison k p j A B) n

/-- The conventional class of a concrete cocycle. -/
def classOf : cycles k p A B n →ₗ[k] (complex k p A B).homology n :=
  CochainOf.classOf (d k p A B) (square k p A B) n

theorem classOf_surjective : Function.Surjective (classOf k p A B n) :=
  CochainOf.classOf_surjective _ (square k p A B) n

theorem cohomologyEquiv_classOf (f : (R A).cocycles k B n) :
    cohomologyEquiv k p A B n ((R A).classOf k B n f) =
      classOf k p A B n (cyclesEquiv k p A B n f) :=
  CochainOf.lifted_classOf _ ((R A).differential_sq k B) _ (square k p A B)
    (comparisonIso k p A B).hom n f (cyclesEquiv k p A B n f) rfl

end CatLib.DavydovYetter.Bar
