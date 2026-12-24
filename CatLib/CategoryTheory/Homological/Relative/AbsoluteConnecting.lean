/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:43:19 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Absolute
public import CatLib.CategoryTheory.Homological.Relative.PostExact

/-! # Compatibility of relative and ordinary connecting morphisms

The comparison from a syzygy to an allowable extension gives an
actual map of short exact sequences. Naturality of Mathlib's extension
class fixes the order of the two factors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v w
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
open Bar Augmented
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C] [HasExt.{w} C]
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a
local notation "H" => fun V N i => CatLib.Bar.relativeExt a V k N i
variable {P : Augmented C} (r : P.Resolves U)
local notation "Coh" => fun V i => HomologicalComplex.homology (P.complex k V) i
open Abelian

namespace AllowableExact

variable {i : X ⟶ Y} {q : Y ⟶ Z} (h : AllowableExact U i q)

theorem absolute_postConnect (x : Coh Z n) :
    r.absolute k X (n+1) (h.postConnect a k r n x) =
      (r.absolute k Z n x).comp h.exact.extClass rfl := by
  obtain ⟨f, rfl⟩ := r.syzygyClass_surjective k Z n x
  obtain ⟨b, t, hb, ht, e⟩ := h.exists_postConnect a k r n (P.syzygyCycle k Z n f)
  obtain ⟨g, rfl⟩ := (r.syzygyCycle_bijective k X (n+1)).surjective t
  have hg : P.embed (n+1) ≫ b = g ≫ i := by
    rw [← cancel_epi (P.project (n+1)), project_embed_assoc, ← assoc, ← ht]
    rfl
  let d : P.stage n ⟶ ShortComplex.mk i q h.zero :=
    { τ₁ := g
      τ₂ := b
      τ₃ := f
      comm₁₂ := hg.symm
      comm₂₃ := hb }
  have eq : (r.shortExact n).extClass.comp (Ext.mk₀ g) (add_zero 1) =
      (Ext.mk₀ f).comp h.exact.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality _ _ d
  rw [← P.syzygyClass_apply, ← P.syzygyClass_apply] at e
  rw [e, Resolves.absolute_syzygyClass, Resolves.absolute_syzygyClass, Resolves.segment,
    Ext.comp_assoc_of_third_deg_zero, eq, Ext.comp_assoc_of_second_deg_zero]

end AllowableExact

end CatLib
