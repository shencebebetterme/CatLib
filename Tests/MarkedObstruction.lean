/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:25:59 +08:00
-/
import CatLib.FusionCategory.Grading.MarkedObstruction
import CatLib.FusionCategory.Grading.LiftedModels

/-! A lift on a marked extension detects the obstruction on its specified base. -/

open CategoryTheory CatLib CatLib.FusionGrading CatLib.BraidedAutEquivClass
open CatLib.BraidedAutEquivClass.LiftClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
    {X : ChargedExtension k G B} {E : BraidedCrossedExtension k G B}
    {L : Discrete G ⥤ BraidedAut k B} [L.Monoidal]

example (h : X.Realizes E) (t : X.charge.Twist L) :
    Nonempty (CrossedBraiding.LiftComparison E.inclusion L) := h.liftComparison t

variable [CharZero k] {H : Type (u+1)} [Group H] (e : G ≃* H)
    (nd : IsMugerNondegenerate B)

example {ρ : H →* BraidedAutEquivClass k B} (x : LiftClasses ρ) :
    (∃ D : BraidedCrossedExtension k G B, ∃ p : D.classesAlong e = ρ,
      p ▸ D.associatedClass e = x) ↔ sectorObstruction₄ nd e.toMonoidHom x = 0 := by
  rw [← exists_representing_iff e nd x]
  exact exists_congr (fun D => (D.representsClass_iff e x).symm)

example {σ : G →* BraidedAutEquivClass k B}
    (d : ∀ g, BraidedAut.cls (L.obj (Discrete.mk g)) = σ g) :
    Nonempty (LiftedExtension L) ↔ sectorObstruction₄ nd e.toMonoidHom
      (BraidedAut.liftClassAlong e d) = 0 :=
  BraidedAut.nonempty_liftedExtension_iff e nd d

section
variable {Y : ChargedExtension k G B} {x : X.charge.Twist L} {y : Y.charge.Twist L}
    {U V : LiftedExtension L}

example (h : X.Realizes E) (t : X.charge.Twist L) :
    ∃ z : CrossedBraiding.LiftComparison E.inclusion L, X.RealizesLift t ⟨E,z⟩ :=
  h.exists_liftComparison t

example (h : X.RealizesLift x U) (v : Y.RealizesLift y V) :
    U.classOf = V.classOf ↔
      ∃ j : X.fixed.2.products.ProductIso Y.fixed.2.products,
        j.Intertwines X.fixed.2.associator.val Y.fixed.2.associator.val ∧
        j.PreservesCharge X.charge Y.charge ∧ j.PreservesTwist x y :=
  LiftedExtension.classOf_eq_iff.trans (h.equivalent_iff v)

end
