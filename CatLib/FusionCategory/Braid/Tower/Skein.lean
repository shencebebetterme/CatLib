/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:40:10 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Fullness
public import CatLib.FusionCategory.Symmetric.PowerTrace
public import CatLib.Modular.SelfCrossing

/-! # Cubic crossings with a one-dimensional tensor unit channel -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory

structure Parameters where
  dim : ℂ
  twist : ℂ
  linear : ℂ
  vacuum : ℂ

/-- The last two adjacent strands, with an arbitrary spectator on the left. -/
def last (Y : C) (f : X ⊗ X ⟶ X ⊗ X) : (Y ⊗ X) ⊗ X ⟶ (Y ⊗ X) ⊗ X :=
  (α_ Y X X).hom ≫ Y ◁ f ≫ (α_ Y X X).inv

def projector (u : Retract (𝟙_ C) (X ⊗ X)) := u.r ≫ u.i

/-- The skein parameters use the idempotent projection on the unit,
so that the choice of cup and cap normalization drops out. -/
structure Skein (p : Parameters) (X : C) [Simple X] where
  ribbon : RibbonStructure C
  unit : Retract (𝟙_ C) (X ⊗ X)
  dim : ribbonTrace ℂ ribbon X (𝟙 X) = p.dim
  nonzero : p.dim ≠ 0
  twist : ribbonTrace ℂ ribbon (X ⊗ X) (β_ X X).hom = p.twist * p.dim
  square : (β_ X X).hom ≫ (β_ X X).hom =
    𝟙 (X ⊗ X) + p.linear • (β_ X X).hom + p.vacuum • projector unit
  eigen : p.twist • (projector unit ≫ (β_ X X).hom) = projector unit
  active : p.vacuum ≠ 0

namespace Skein
variable {p : Parameters} [Simple X] (s : Skein p X)
local notation "tr" => ribbonTrace ℂ s.ribbon
local notation "E" => projector s.unit

abbrev g (X Y : C) := (lastCrossing X Y).hom
def e (Y : C) := last Y (projector s.unit)

theorem cyclic (f : Y ⟶ Z) (h : Z ⟶ Y) : tr Y (f ≫ h) = tr Z (h ≫ f) :=
  congrArg (TensorCategory.unitEndEquiv C ℂ).symm (s.ribbon.trace_cyclic f h)

theorem free (f : Y ⟶ Y) : tr (Y ⊗ X) (f ▷ X) = p.dim * tr Y f := by
  rw [ribbonTrace_partialRight_over,pivotalPartialRight_free ℂ,map_smul,smul_eq_mul,
    ← ribbonTrace_id_eq_pivotalDimension,s.dim]

theorem trace_projector : tr (X ⊗ X) E = 1 := by
  rw [projector,s.cyclic,s.unit.retract,ribbonTrace_tensorUnit]

private theorem markov {f : X ⊗ X ⟶ X ⊗ X} {c : ℂ} (v : tr (X ⊗ X) f = c * p.dim)
    (a : Y ⊗ X ⟶ Y ⊗ X) :
    tr ((Y ⊗ X) ⊗ X) (last Y f ≫ a ▷ X) = c * tr (Y ⊗ X) a := by
  let P := s.ribbon.toBraidingTwist.toPivotal
  obtain ⟨b,h⟩ := (split_of_isAlgClosed C ℂ X).surjective (End.of (pivotalPartialRight P f))
  have eq : pivotalPartialRight P f = b • 𝟙 X := by
    simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom h).symm
  rw [ribbonTrace_partialRight_over,eq,map_smul,smul_eq_mul,s.dim] at v
  obtain rfl := mul_right_cancel₀ s.nonzero v
  rw [ribbonTrace_partialRight_over,pivotalPartialRight_post,last,pivotalPartialRight_whiskerLeft,
    eq,whiskerLeft_smul,whiskerLeft_id,Linear.smul_comp,id_comp,map_smul,smul_eq_mul]

theorem crossing (a : Y ⊗ X ⟶ Y ⊗ X) :
    tr ((Y ⊗ X) ⊗ X) (g X Y ≫ a ▷ X) = p.twist * tr (Y ⊗ X) a :=
  s.markov s.twist a

theorem vacuum (a : Y ⊗ X ⟶ Y ⊗ X) :
    tr ((Y ⊗ X) ⊗ X) (s.e Y ≫ a ▷ X) = p.dim⁻¹ * tr (Y ⊗ X) a :=
  s.markov (s.trace_projector.trans (inv_mul_cancel₀ s.nonzero).symm) a

theorem trace_e (Y : C) : tr ((Y ⊗ X) ⊗ X) (s.e Y) = tr Y (𝟙 Y) := by
  have h := s.vacuum (𝟙 (Y ⊗ X))
  rw [id_whiskerRight,comp_id,← id_whiskerRight Y X,s.free,inv_mul_cancel_left₀ s.nonzero] at h
  exact h

/-- Sandwiching an endomorphism between the two projections in degree three
leaves only a scalar, computed by closing the last strand. -/
theorem sandwich : s.e X ≫ (β_ X X).hom ▷ X ≫ s.e X = (p.twist / p.dim) • s.e X := by
  let U := (X ⊗ X) ⊗ X
  let d : Retract X U := {
    i := (ρ_ X).inv ≫ X ◁ s.unit.i ≫ (α_ X X X).inv
    r := (α_ X X X).hom ≫ X ◁ s.unit.r ≫ (ρ_ X).hom
    retract := by simp only [assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,s.unit.retract,
      whiskerLeft_id,id_comp,Iso.inv_hom_id] }
  have eq : s.e X = d.r ≫ d.i := by
    simp only [e,last,projector,whiskerLeft_comp,d,assoc,Iso.hom_inv_id_assoc]
  obtain ⟨b,h⟩ := (split_of_isAlgClosed C ℂ X).surjective
    (End.of (d.i ≫ (β_ X X).hom ▷ X ≫ d.r))
  have scalar : d.i ≫ (β_ X X).hom ▷ X ≫ d.r = b • 𝟙 X := by
    simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom h).symm
  have t := s.vacuum (β_ X X).hom
  rw [s.twist,eq,assoc,s.cyclic,assoc,scalar,map_smul,smul_eq_mul,s.dim,mul_left_comm,
    inv_mul_cancel₀ s.nonzero,mul_one] at t
  rw [eq,assoc,reassoc_of% scalar,Linear.smul_comp,id_comp,Linear.comp_smul,← t,
    mul_div_cancel_right₀ _ s.nonzero]

end Skein
end CatLib.BraidTower
