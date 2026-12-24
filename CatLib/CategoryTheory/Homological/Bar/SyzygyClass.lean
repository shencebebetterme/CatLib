/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:48:50 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Syzygy

/-! # Computing relative Ext from a syzygy

In positive degree the quotient identifies maps differing by
a map that extends to the previous resolution term.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Abelian C] (P : Augmented C)
variable (k : Type*) [CommRing k] [Linear k C] (Y : C) (n : ℕ)

def syzygyCycle : (P.syzygy n ⟶ Y) →ₗ[k] P.cocycles k Y n where
  toFun f := ⟨P.project n ≫ f, by
    change P.d (n+1) ≫ P.project n ≫ f = 0
    rw [← assoc, d_project, zero_comp]⟩
  map_add' _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)
  map_smul' _ _ := Subtype.ext (Linear.comp_smul _ _ _ _ _ _)

def syzygyClass : (P.syzygy n ⟶ Y) →ₗ[k] (P.complex k Y).homology n :=
  (P.classOf k Y n).comp (P.syzygyCycle k Y n)

theorem syzygyClass_apply (f : P.syzygy n ⟶ Y) :
    P.syzygyClass k Y n f = P.classOf k Y n (P.syzygyCycle k Y n f) := rfl

theorem syzygyClass_eq_zero (f : P.syzygy (n+1) ⟶ Y) :
    P.syzygyClass k Y (n+1) f = 0 ↔ ∃ b, P.embed (n+1) ≫ b = f := by
  rw [syzygyClass_apply, classOf_eq_zero, boundary_succ]
  refine exists_congr fun b => ?_
  rw [← cancel_epi (P.project (n+1)), project_embed_assoc]
  rfl

variable {P} {D : Type*} [Category* D] {U : C ⥤ D} (hP : P.Resolves U)
include hP

theorem Resolves.syzygyCycle_bijective : Function.Bijective (P.syzygyCycle k Y n) := by
  let := hP.epi_project n
  refine ⟨fun _ _ h => (cancel_epi (P.project n)).mp (congrArg Subtype.val h), fun x => ?_⟩
  cases n with
  | zero =>
    let := hP.epi
    obtain ⟨f, hf⟩ := (hP.exact 0).desc' x.val x.property
    exact ⟨f, Subtype.ext hf⟩
  | succ n =>
    exact ⟨(P.part (n+1)).descOpcycles x.val x.property,
      Subtype.ext ((P.part (n+1)).p_descOpcycles _ _)⟩

theorem Resolves.syzygyClass_surjective : Function.Surjective (P.syzygyClass k Y n) :=
  (P.classOf_surjective k Y n).comp (hP.syzygyCycle_bijective k Y n).2

end CatLib.Augmented
