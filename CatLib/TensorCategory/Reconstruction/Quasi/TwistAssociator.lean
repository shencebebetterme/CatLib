/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:41:10 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.TwistFactors

/-! # The five factors of the associator under a twist (EGNO 5.12.6)

The two relative comparison maps intertwine the associators of diagram
(5.20). Solving for the second associator gives precisely the product
of five factors in the book, with both inverse factors on the left.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory
open scoped TensorProduct MonoidalCategory.ExternalProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    (F : C ⥤ ModuleCat.{w} k) (J K : QuasiFiberStructure k F)
local notation "T" => quasiTwist k F J K
local notation "Δ" => quasiComul k F J

/-- The relative changes of the two sides in (5.20) intertwine their associators. -/
theorem quasiAssociator_twist_intertwine :
    TensorLeg.deltaLast Δ (T).val * TensorLeg.lastTwo (T).val * (quasiAssociator k F K).val =
    (quasiAssociator k F J).val * (TensorLeg.deltaFirst Δ (T).val * TensorLeg.firstTwo (T).val) := by
  let := J.base.linear
  let := J.base.preservesFiniteLimits
  let := J.base.finite
  let := F.additive_of_preserves_binary_products
  apply (tripleEndAlgEquiv k F).injective
  change tripleEndAlgHom k F (_ * _) = tripleEndAlgHom k F (_ * _)
  refine End.ext (NatTrans.ext (funext fun (X, Y, Z) => ?_))
  rw [tripleApp_mul, twist_right_factors, tripleApp_mul, twist_left_factors,
    quasiAssociator_app, quasiAssociator_app]
  simp only [quasiAssociatorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- EGNO's five-factor law, even without the unit constraints. -/
theorem quasiAssociator_twist :
    quasiAssociator k F K =
      (Units.map TensorLeg.lastTwo.toMonoidHom T)⁻¹ *
      (Units.map (TensorLeg.deltaLast Δ).toMonoidHom T)⁻¹ * quasiAssociator k F J *
      Units.map (TensorLeg.deltaFirst Δ).toMonoidHom T *
      Units.map TensorLeg.firstTwo.toMonoidHom T := by
  have h : (Units.map (TensorLeg.deltaLast Δ).toMonoidHom T *
      Units.map TensorLeg.lastTwo.toMonoidHom T) * quasiAssociator k F K =
      quasiAssociator k F J * (Units.map (TensorLeg.deltaFirst Δ).toMonoidHom T *
      Units.map TensorLeg.firstTwo.toMonoidHom T) :=
    Units.ext (quasiAssociator_twist_intertwine k F J K)
  simpa only [mul_inv_rev, mul_assoc] using (eq_inv_mul_iff_mul_eq.mpr h)

variable (hJ : J.IsNormalized) (hK : K.IsNormalized) (hu : J.unitIso = K.unitIso)

theorem normalizedTwist_twistedAssociator :
    (normalizedTwist k F J K hJ hK hu).twistedAssociator = quasiAssociator k F K :=
  (quasiAssociator_twist k F J K).symm

include hu in
/-- A normalized change of comparison recovers all three structure maps
of the second quasi-bialgebra by the same twist. -/
theorem exists_normalizedTwist :
    ∃ t : (quasiBialgebra k F J hJ).Twist,
      t.twistedDelta = (quasiBialgebra k F K hK).delta ∧
      (quasiBialgebra k F J hJ).counit = (quasiBialgebra k F K hK).counit ∧
      t.twistedAssociator = (quasiBialgebra k F K hK).associator :=
  ⟨normalizedTwist k F J K hJ hK hu, normalizedTwist_twistedDelta k F J K hJ hK hu,
    quasiCounit_eq_of_unit k F J K hu, normalizedTwist_twistedAssociator k F J K hJ hK hu⟩

end CatLib.FiberEnd
