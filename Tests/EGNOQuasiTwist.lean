/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:42:24 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.TwistAssociator

/-! EGNO 5.12.6. Neither formula needs rigidity or a split ground field. -/
open CategoryTheory CatLib CatLib.FiberEnd
open scoped TensorProduct
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J K : QuasiFiberStructure k F)
local notation "T" => quasiTwist k F J K
local notation "Δ" => quasiComul k F J

example (a : End F) : quasiComul k F K a = (T⁻¹).val * Δ a * (T).val :=
  quasiComul_twist k F J K a

example : quasiAssociator k F K =
    (Units.map TensorLeg.lastTwo.toMonoidHom T)⁻¹ *
    (Units.map (TensorLeg.deltaLast Δ).toMonoidHom T)⁻¹ * quasiAssociator k F J *
    Units.map (TensorLeg.deltaFirst Δ).toMonoidHom T *
    Units.map TensorLeg.firstTwo.toMonoidHom T :=
  quasiAssociator_twist k F J K

variable (hJ : J.IsNormalized) (hK : K.IsNormalized) (hu : J.unitIso = K.unitIso)

example : (normalizedTwist k F J K hJ hK hu).twistedDelta = (quasiBialgebra k F K hK).delta :=
  normalizedTwist_twistedDelta k F J K hJ hK hu

example : (normalizedTwist k F J K hJ hK hu).twistedAssociator =
    (quasiBialgebra k F K hK).associator :=
  normalizedTwist_twistedAssociator k F J K hJ hK hu

include hu in
example :
    ∃ t : (quasiBialgebra k F J hJ).Twist,
      t.twistedDelta = (quasiBialgebra k F K hK).delta ∧
      (quasiBialgebra k F J hJ).counit = (quasiBialgebra k F K hK).counit ∧
      t.twistedAssociator = (quasiBialgebra k F K hK).associator :=
  exists_normalizedTwist k F J K hJ hK hu

#print axioms CatLib.FiberEnd.quasiTwist
#print axioms CatLib.FiberEnd.quasiTwist_apply
#print axioms CatLib.FiberEnd.quasiComul_twist
#print axioms CatLib.FiberEnd.quasiTwist_counit_left
#print axioms CatLib.FiberEnd.quasiTwist_counit_right
#print axioms CatLib.FiberEnd.normalizedTwist
#print axioms CatLib.FiberEnd.normalizedTwist_twistedDelta
#print axioms CatLib.FiberEnd.twist_left_factors
#print axioms CatLib.FiberEnd.twist_right_factors
#print axioms CatLib.FiberEnd.quasiAssociator_twist_intertwine
#print axioms CatLib.FiberEnd.quasiAssociator_twist
#print axioms CatLib.FiberEnd.normalizedTwist_twistedAssociator
#print axioms CatLib.FiberEnd.exists_normalizedTwist
