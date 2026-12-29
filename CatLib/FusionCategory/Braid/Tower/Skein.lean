/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:40:10 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Fullness
public import CatLib.FusionCategory.Braid.Tower.Markov
public import CatLib.Modular.SelfCrossing

/-! # Quadratic crossings and cubic crossings with a tensor unit channel -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open MonoidalLinear MonoidalPreadditive ArtinBraid BraidedCategory

structure Parameters where
  dim : ℂ
  twist : ℂ
  linear : ℂ
  vacuum : ℂ

def projector (u : Retract (𝟙_ C) (X ⊗ X)) := u.r ≫ u.i

/-- A cubic relation has an extra summand on the tensor unit channel.
In the Hecke case this summand is zero and no duality of the generator is needed. -/
inductive Shape
  | cubic
  | hecke (a : ℂˣ)

def Shape.constant : Shape → ℂ
  | .cubic => 1
  | .hecke a => a

theorem Shape.constant_ne (σ : Shape) : σ.constant ≠ 0 := by
  cases σ with
  | cubic => exact one_ne_zero
  | hecke a => exact a.ne_zero

def Shape.weight : Shape → ℂ
  | .cubic => 1
  | .hecke _ => 0

abbrev Shape.Channel (X : C) : Shape → Type
  | .cubic => Retract (𝟙_ C) (X ⊗ X)
  | .hecke _ => Unit

def Shape.cut (X : C) : (σ : Shape) → σ.Channel X → (X ⊗ X ⟶ X ⊗ X)
  | .cubic, u => projector u
  | .hecke _, _ => 0

/-- The skein parameters use the idempotent projection on the unit,
so that the choice of cup and cap normalization drops out. -/
structure LocalRule (p : Parameters) (X : C) [Simple X] (σ : Shape := .cubic) where
  pivot : PivotalStructure C
  operator : X ⊗ X ⟶ X ⊗ X
  unit : σ.Channel X
  dim : pivotalScalarTrace ℂ pivot X (𝟙 X) = p.dim
  nonzero : p.dim ≠ 0
  twist : pivotalScalarTrace ℂ pivot (X ⊗ X) operator = p.twist * p.dim
  square : operator ≫ operator =
    σ.constant • 𝟙 (X ⊗ X) + p.linear • operator + p.vacuum • σ.cut X unit
  eigen : p.twist • (σ.cut X unit ≫ operator) = σ.cut X unit
  active : p.vacuum ≠ 0
  yangBaxter : last X operator ≫ operator ▷ X ≫ last X operator =
    operator ▷ X ≫ last X operator ≫ operator ▷ X

section Braided
variable [BraidedCategory C]

/-- A generator with specified ribbon trace and local polynomial.
Its self-braiding realizes a local rule on the underlying fusion category. -/
structure Skein (p : Parameters) (X : C) [Simple X] (σ : Shape := .cubic) where
  ribbon : RibbonStructure C
  unit : σ.Channel X
  dim : ribbonTrace ℂ ribbon X (𝟙 X) = p.dim
  nonzero : p.dim ≠ 0
  twist : ribbonTrace ℂ ribbon (X ⊗ X) (β_ X X).hom = p.twist * p.dim
  square : (β_ X X).hom ≫ (β_ X X).hom =
    σ.constant • 𝟙 (X ⊗ X) + p.linear • (β_ X X).hom + p.vacuum • σ.cut X unit
  eigen : p.twist • (σ.cut X unit ≫ (β_ X X).hom) = σ.cut X unit
  active : p.vacuum ≠ 0

variable {p : Parameters} {σ : Shape} [Simple X]

def Skein.system (s : Skein p X σ) : LocalRule p X σ where
  pivot := s.ribbon.toBraidingTwist.toPivotal
  operator := (β_ X X).hom
  unit := s.unit
  dim := s.dim
  nonzero := s.nonzero
  twist := s.twist
  square := s.square
  eigen := s.eigen
  active := s.active
  yangBaxter := by
    have h := congrArg (fun f => (α_ X X X).hom ≫ f ≫ (α_ X X X).inv)
      (yang_baxter X X X).symm
    simpa only [last,assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,comp_id] using h

abbrev Skein.g (X Y : C) := (lastCrossing X Y).hom
end Braided

theorem trace_unit (p : PivotalStructure C) : pivotalScalarTrace ℂ p (𝟙_ C) (𝟙 _) = 1 :=
  (pivotalScalarTrace_id ℂ p _).trans (pivotalDimension_unit p)

namespace LocalRule
variable {p : Parameters} {σ : Shape} [Simple X] (s : LocalRule p X σ)
local notation "tr" => pivotalScalarTrace ℂ s.pivot
local notation "E" => σ.cut X s.unit

def g (Y : C) := last Y s.operator
def e (Y : C) := last Y (σ.cut X s.unit)

theorem cyclic (f : Y ⟶ Z) (h : Z ⟶ Y) : tr Y (f ≫ h) = tr Z (h ≫ f) :=
  pivotalScalarTrace_cyclic ℂ s.pivot f h

theorem free (f : Y ⟶ Y) : tr (Y ⊗ X) (f ▷ X) = p.dim * tr Y f := by
  rw [trace_partial,pivotalPartialRight_free ℂ,map_smul,smul_eq_mul,
    ← pivotalScalarTrace_id,s.dim]

theorem trace_projector : tr (X ⊗ X) E = σ.weight := by
  cases σ with
  | hecke => exact map_zero _
  | cubic => rw [Shape.cut,projector,s.cyclic,s.unit.retract,trace_unit]; rfl

theorem strand_dimension : pivotalDimension ℂ s.pivot X = p.dim :=
  (pivotalScalarTrace_id ℂ s.pivot X).symm.trans s.dim

theorem crossing (a : Y ⊗ X ⟶ Y ⊗ X) :
    tr ((Y ⊗ X) ⊗ X) (s.g Y ≫ a ▷ X) = p.twist * tr (Y ⊗ X) a :=
  markov ℂ s.pivot (f:=s.operator) (by rw [s.strand_dimension,s.twist]) a

theorem vacuum (a : Y ⊗ X ⟶ Y ⊗ X) :
    tr ((Y ⊗ X) ⊗ X) (s.e Y ≫ a ▷ X) = σ.weight * p.dim⁻¹ * tr (Y ⊗ X) a :=
  markov ℂ s.pivot (f:=E) (by
    rw [s.strand_dimension,s.trace_projector,mul_assoc,inv_mul_cancel₀ s.nonzero,mul_one]) a

theorem trace_e (Y : C) : tr ((Y ⊗ X) ⊗ X) (s.e Y) = σ.weight * tr Y (𝟙 Y) := by
  have h := s.vacuum (𝟙 (Y ⊗ X))
  rw [id_whiskerRight,comp_id,← id_whiskerRight Y X,s.free,mul_assoc,inv_mul_cancel_left₀ s.nonzero] at h
  exact h

/-- Sandwiching an endomorphism between the two projections in degree three
leaves only a scalar, computed by closing the last strand. -/
theorem sandwich : s.e X ≫ s.operator ▷ X ≫ s.e X = (p.twist / p.dim) • s.e X := by
  cases σ
  case hecke => simp [e,last,Shape.cut]
  let U := (X ⊗ X) ⊗ X
  let d : Retract X U := {
    i := (ρ_ X).inv ≫ X ◁ s.unit.i ≫ (α_ X X X).inv
    r := (α_ X X X).hom ≫ X ◁ s.unit.r ≫ (ρ_ X).hom
    retract := by simp only [assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,s.unit.retract,
      whiskerLeft_id,id_comp,Iso.inv_hom_id] }
  have eq : s.e X = d.r ≫ d.i := by
    simp only [e,last,Shape.cut,projector,whiskerLeft_comp,d,assoc,Iso.hom_inv_id_assoc]
  obtain ⟨b,h⟩ := (split_of_isAlgClosed C ℂ X).surjective
    (End.of (d.i ≫ s.operator ▷ X ≫ d.r))
  have scalar : d.i ≫ s.operator ▷ X ≫ d.r = b • 𝟙 X := by
    simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom h).symm
  have t := s.vacuum s.operator
  rw [Shape.weight,one_mul,s.twist,eq,assoc,s.cyclic,assoc,scalar,map_smul,smul_eq_mul,s.dim,mul_left_comm,
    inv_mul_cancel₀ s.nonzero,mul_one] at t
  rw [eq,assoc,reassoc_of% scalar,Linear.smul_comp,id_comp,Linear.comp_smul,← t,
    mul_div_cancel_right₀ _ s.nonzero]

end LocalRule
end CatLib.BraidTower
