/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:19:42 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Annulus
public import CatLib.FusionCategory.Braid.Tower.Local

/-! # Diagonal entry of a quadratic crossing

Compress the annulus identity to a path through a specified intermediate
simple. The quadratic relation eliminates a second copy of the crossing.
The resulting scalar equation is valid even before dividing by the
spectral gap.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category Limits MonoidalCategory MonoidalLinear ArtinBraid FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A compression identity for two operators satisfying the quadratic
and annulus equations. -/
theorem quadratic_compression {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {X Y : C} [Simple X] (v : Retract X Y)
    (A B : Y ⟶ Y) [Mono A] (a t u s x : k)
    (left : v.i ≫ A = a • v.i) (right : A ≫ v.r = a • v.r)
    (loop : v.i ≫ B ≫ A ≫ B ≫ A = t • v.i)
    (quadratic : B ≫ B = u • 𝟙 Y + s • B) (entry : v.i ≫ B ≫ v.r = x • 𝟙 X) :
    (t - a^2 * u) * x = t * s := by
  let T := v.i ≫ B ≫ A
  have step : a • (T ≫ B) = t • v.i := by
    apply (cancel_mono A).mp
    simp only [T,Linear.smul_comp,assoc,loop,left,smul_comm t a]
  have stepR := congrArg (fun f => f ≫ v.r) step
  rw [Linear.smul_comp,Linear.smul_comp,v.retract] at stepR
  have eq := congrArg (fun f => f ≫ B ≫ v.r) step
  rw [Linear.smul_comp,Linear.smul_comp,entry,assoc,← assoc B,quadratic,
    Preadditive.add_comp,Linear.smul_comp,id_comp,Linear.smul_comp,
    Preadditive.comp_add,Linear.comp_smul,Linear.comp_smul,smul_add,smul_comm a s,
    ← assoc T B,stepR] at eq
  have mid : T ≫ v.r = a • x • 𝟙 X := by
    unfold T
    rw [assoc,assoc,right,Linear.comp_smul,Linear.comp_smul,entry]
  rw [mid,smul_smul,smul_smul,smul_smul,smul_smul,smul_smul,← add_smul] at eq
  have key := smul_left_injective k (id_nonzero X) eq
  linear_combination -key

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {i j z x : SimpleClass C}

/-- Compute the diagonal coefficient on the path from z to i passing
through j in two right tensor products by x. -/
theorem lastCrossing_compression (r : RibbonStructure C)
    (v : Retract j.rep (z.rep ⊗ x.rep)) (w : Retract i.rep (j.rep ⊗ x.rep))
    (u s a : ℂ) (h : (β_ x.rep x.rep).hom ≫ (β_ x.rep x.rep).hom =
      u • 𝟙 _ + s • (β_ x.rep x.rep).hom)
    (entry : (w.i ≫ v.i ▷ x.rep) ≫ (lastCrossing x.rep z.rep).hom ≫ v.r ▷ x.rep ≫ w.r =
      a • 𝟙 i.rep) :
    (twistScalar ℂ r z * twistScalar ℂ r i - (twistScalar ℂ r j)^2 * u) * a =
      twistScalar ℂ r z * twistScalar ℂ r i * s := by
  let path : Retract i.rep ((z.rep ⊗ x.rep) ⊗ x.rep) :=
    ⟨w.i ≫ v.i ▷ x.rep,v.r ▷ x.rep ≫ w.r,by
      rw [assoc,← assoc (v.i ▷ x.rep),← comp_whiskerRight,v.retract,id_whiskerRight,
        id_comp,w.retract]⟩
  refine quadratic_compression path (r.θ.hom.app (z.rep ⊗ x.rep) ▷ x.rep)
    (lastCrossing x.rep z.rep).hom _ _ _ _ _ ?_ ?_ ?_ ?_ entry
  · dsimp only [path]
    rw [assoc,← comp_whiskerRight,eigen,smul_whiskerRight,Linear.comp_smul]
  · dsimp only [path]
    rw [← assoc,← comp_whiskerRight,eigen_out,smul_whiskerRight,Linear.smul_comp]
  · rw [annulus,Linear.comp_smul,eigen,smul_smul]
  · have g := congrArg (last z.rep) h
    rw [last_comp,last_add,last_smul,last_smul,last_id] at g
    exact g

end CatLib.BraidTower
