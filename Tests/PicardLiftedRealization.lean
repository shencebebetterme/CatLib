/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:18:48 +08:00
-/
import CatLib.FusionCategory.Grading.PicardLiftedRealization

/-! The marked crossed realization carries the given tensor action. -/

open CategoryTheory CatLib CatLib.BraidedAutEquivClass CatLib.PicardMultiplication.CoherentReassociation
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u
variable {k G : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Finite G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {H : Type (u+1)} [Group H] (e : G ≃* H) (nd : IsMugerNondegenerate C)
    {ρ : H →* BraidedAutEquivClass k C} {D : Discrete H ⥤ BraidedAut k C} [D.Monoidal]
    (d : ∀ g, BraidedAut.cls (D.obj (Discrete.mk g)) = ρ g)
    {P : PicardMultiplication k G C}
    (p : LiftClasses.HasSectors nd e.toMonoidHom (BraidedAut.liftClass d) P)
local notation "L" => Discrete.monoidalFunctor e.toMonoidHom ⋙ D
local notation "O" => LiftClasses.sectorObstruction₄ nd e.toMonoidHom (BraidedAut.liftClass d)

example (y : LiftClasses ρ) (v : LiftClasses.sectorObstruction₄ nd e.toMonoidHom y = 0) :
    ∃ E : BraidedCrossedExtension k G C, E.RepresentsClass e y :=
  LiftClasses.exists_representing e y v

example (v : (O) = 0) : Nonempty (LiftedExtension (L)) :=
  LiftClasses.exists_lifted v

include p
example {a : P.Reassociation} (h : P.CompatibleReassociation a) :
    (O) = 0 ↔ ∃ s, ∃ R : (P.homogeneousGrading a).FusionRealization s,
      ∃ E : LiftedExtension (L), R.HasTarget E.extension.total :=
  p.sectorObstruction₄_eq_zero_iff_lifted h

example (v : (O) = 0) (c a : P.CoherentReassociation)
    (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3) :
    letI := p.coherentTorsor v
    ξ +ᵥ classOf c = classOf a ↔
      ∃ (z : G → G → G → kˣ) (hz : IsAssociatorCocycle z), IsNormalizedAssociator z ∧
        hz.cohomologyClass = ξ ∧
        (∃ R : (P.homogeneousGrading c.val).FusionRealization z,
          ∃ E : LiftedExtension (L), R.HasTarget E.extension.total) ∧
        ∃ J : P.BalancedTensorator, J.Intertwines (c.twist hz).val a.val :=
  p.lifted_vadd_iff v c a ξ

omit p in
example {τ : G →* BraidedAutEquivClass k C} {T : Discrete G ⥤ BraidedAut k C} [T.Monoidal]
    (a : ∀ g, BraidedAut.cls (T.obj (Discrete.mk g)) = τ g)
    (v : LiftClasses.sectorObstruction₄ nd e.toMonoidHom (BraidedAut.liftClassAlong e a) = 0) :
    Nonempty (LiftedExtension T) :=
  BraidedAut.nonempty_liftedExtension e nd a v
