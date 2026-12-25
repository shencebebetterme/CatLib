/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:12:36 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.AbsoluteShift
public import CatLib.CategoryTheory.Homological.Relative.CompareExtension

/-! # The comparison with Ext in degrees zero and one

An allowable epimorphism from an ordinary projective suffices to
compare degree one. No projectivity of the higher syzygies or of
the bar terms is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Abelian
universe w
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] {U : C ⥤ D}
  {P : Augmented C} (k : Type*) [CommRing k] [Linear k C] [HasExt.{w} C]
  (r : P.Resolves U) (Y : C) (n : ℕ)
namespace Augmented.Resolves

theorem absolute_one (x : (P.complex k Y).homology 1) :
    r.absolute k Y 1 x = r.toExtension k Y 0 x := by
  rw [absolute_succ, segment, Ext.mk₀_id_comp]

theorem absolute_one_injective : Function.Injective (r.absolute k Y 1) := by
  intro x y e
  rw [absolute_one, absolute_one] at e
  exact r.toExtension_injective k Y 0 e

theorem absolute_one_bijective {Q : C} [Projective Q] (q : Q ⟶ P.obj 0)
    (s : IsSplitEpi (U.map q)) : Function.Bijective (r.absolute k Y 1) := by
  refine ⟨r.absolute_one_injective k Y, ?_⟩
  intro t
  have ht : t ∈ LinearMap.range (r.toExtension k Y 0) := by
    rw [mem_range_toExtension]
    obtain ⟨f, hf⟩ := r.projective 0 q (P.project 0)
    rw [← hf, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      Ext.eq_zero_of_projective ((Ext.mk₀ q).comp t (zero_add 1)), Ext.comp_zero]
  obtain ⟨x, rfl⟩ := ht
  exact ⟨x, r.absolute_one k Y x⟩

end Augmented.Resolves

end CatLib
