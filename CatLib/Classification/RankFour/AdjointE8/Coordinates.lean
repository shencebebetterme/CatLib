/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:02:49 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Parameters

/-! # Recovering the crossing and the trivalent dimension from the intrinsic parameter -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open FusionTable FusionCenter
local notation "L" => Model.adjointE8.table_laws

/-- The spherical dimension at the trivalent generator. -/
def Parameter.trivalent (p : Parameter) : ℂ :=
  (-2100 + 1425*p.dimension - 250*p.dimension^2 + 6*p.dimension^3)/75

/-- The trivalent braiding eigenvalue is the square root whose negative
has order five. -/
def Parameter.crossing (p : Parameter) : ℂ := -(p.scalar^3)

theorem Parameter.crossing_eq (p : Parameter) {z : ℂ}
    (prim : IsPrimitiveRoot (-z) 5) (ev : z^2 = p.scalar) :
    p.crossing = z := by
  unfold crossing
  rw [← ev]
  linear_combination z * prim.pow_eq_one

theorem Parameter.golden_eq (p : Parameter) {a z : ℂ}
    (g : a^2 + a = 1) (q : z^2 + a*z + 1 = 0) (ev : z^2 = p.scalar) :
    goldenCharacter p.dimension = 1 + a := by
  have nz : z^2 ≠ 0 := ev.symm ▸ p.primitive.ne_zero (by decide)
  have e := p.equation
  rw [← ev] at e
  apply mul_right_cancel₀ nz
  linear_combination e - (z^2-a*z+1)*q - z^2*g

variable (P : Realization ℂ L)

theorem trivalent_character (p : PivotalStructure P.C) (hs : p.IsSpherical) :
    (parameter P).trivalent = pivotalDimension ℂ p (P.labels 3).rep := by
  let := Fintype.ofEquiv _ P.labels
  have w := (Character.ofTable P.table_eq p).coordinates.2.2
  unfold Parameter.trivalent
  change (-2100 + 1425*TensorCategory.globalDim ℂ P.C - 250*TensorCategory.globalDim ℂ P.C^2 +
    6*TensorCategory.globalDim ℂ P.C^3)/75 = (Character.ofTable P.table_eq p).y
  rw [FusionCategory.intrinsicDim_eq ℂ P.C (fun i => p.iso.app i.rep),
    spherical_dimension_sum ℂ p hs,← character_dimension P.table_eq p,← w]
  ring

theorem trivalent_product {a z : ℂ}
    (g : a^2 + a = 1) (q : z^2 + a*z + 1 = 0) (ev : z^2 = (parameter P).scalar) :
    (parameter P).trivalent^2 = (2+a)*(parameter P).trivalent + 1 := by
  obtain ⟨p,hs,_⟩ := spherical (C := P.C) ⟨P.identification⟩
  have d := (parameter P).golden_eq g q ev
  change goldenCharacter (TensorCategory.globalDim ℂ P.C) = 1 + a at d
  rw [goldenCharacter_eq P.table_eq p hs] at d
  rw [trivalent_character P p hs]
  let w := Character.ofTable P.table_eq p
  change w.a = 1 + a at d
  change w.y ^ 2 = (2+a)*w.y + 1
  linear_combination w.yy - w.ay + w.y*d

end CatLib.RankFour.AdjointE8
