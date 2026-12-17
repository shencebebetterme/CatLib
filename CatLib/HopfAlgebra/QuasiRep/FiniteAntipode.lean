/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:49:46 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Dual
public import CatLib.TensorCategory.OneSidedRigidity
public import CatLib.TensorCategory.Reconstruction.Quasi.Recovery

/-! # Bijectivity of a finite-dimensional quasi-antipode (EGNO Remark 5.13.3)

By Proposition 4.2.10 every finite-dimensional representation is isomorphic
to a dual representation. Its action therefore detects an element only
through the image under the antipode. Together the representations separate
elements, by the regular representation calculation.
-/

@[expose] public section
namespace CatLib.QuasiAntipode

open CategoryTheory MonoidalCategory QuasiBialgebra FiniteModuleRep
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
    {Q : QuasiBialgebra k H} (s : QuasiAntipode Q)

/-- Essential surjectivity of double dualization implies that each module
is a dual. This uses no inverse of the antipode. -/
theorem exists_iso_dual (X : FiniteModuleRep k H) :
    ∃ Y : FiniteModuleRep k H, Nonempty (X ≅ s.dual Y) := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := Q.ringCategory
  let := finiteAbelianOfLarge k H
  let := s.rightRigidCategory
  let := RingCategory.doubleDual_isEquivalence k (FiniteModuleRep k H)
  let D := doubleDual (FiniteModuleRep k H)
  exact ⟨s.dual (D.objPreimage X), ⟨(D.objObjPreimageIso X).symm⟩⟩

/-- If two elements have the same antipode, every dual representation
and hence every representation has the same action on them. -/
theorem action_eq_of_antipode_eq {a b : H} (h : s.S a = s.S b)
    (X : FiniteModuleRep k H) (x : X.V) : X.ρ a x = X.ρ b x := by
  obtain ⟨Y, ⟨i⟩⟩ := s.exists_iso_dual X
  apply ((forget k H).mapIso i).toLinearEquiv.injective
  change i.hom.hom.hom (X.ρ a x) = i.hom.hom.hom (X.ρ b x)
  rw [i.hom.comm, i.hom.comm]
  apply LinearMap.ext
  intro y
  rw [s.dual_ρ_apply, s.dual_ρ_apply, show unopAntipode s.S a = unopAntipode s.S b from
    congrArg MulOpposite.unop h]

/-- Every antipode of a finite-dimensional quasi-bialgebra is injective. -/
theorem injective : Function.Injective s.S := by
  intro a b h
  apply (endAlgEquivOfLarge k H).injective
  refine End.ext (NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
  rw [endAlgEquivOfLarge_apply, endAlgEquivOfLarge_apply]
  exact s.action_eq_of_antipode_eq h X x

/-- EGNO 5.13.3. A quasi-antipode in finite dimension is automatically bijective. -/
theorem bijective : Function.Bijective s.S := by
  have hi : Function.Injective (unopAntipode s.S) :=
    (MulOpposite.opLinearEquiv k).symm.injective.comp s.injective
  have hs : Function.Surjective (unopAntipode s.S) :=
    LinearMap.injective_iff_surjective.mp hi
  exact (MulOpposite.opLinearEquiv k).bijective.comp (show Function.Bijective (unopAntipode s.S)
    from ⟨hi, hs⟩)

include s in
/-- Thus the existence of any quasi-antipode suffices in finite dimension. -/
theorem isQuasiHopf : Q.IsQuasiHopf := ⟨s, s.bijective⟩

end CatLib.QuasiAntipode
