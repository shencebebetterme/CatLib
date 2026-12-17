/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:25:59 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Fitting
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.FusionRing.BasedExamples
public import CatLib.TensorCategory.GrothendieckBasis

/-! # Recognizing categorifications of an integral group ring

For EGNO 4.10.3 the group labels are part of the categorification. A bijection
between these labels and the simples determines the based-ring isomorphism
precisely when it respects the tensor unit and multiplication up to isomorphism.
The argument uses finite length of individual objects, with no bound on the
number of simple classes, as in the correction to Definition 4.10.1.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C]

/-- An object with just one composition factor is isomorphic to that factor. -/
theorem ObjectCompositionSeries.iso_of_factors_singleton {X Y : C} [Simple Y]
    (s : ObjectCompositionSeries X) (h : s.factors = {SimpleClass.of Y}) :
    Nonempty (X ≅ Y) := by
  cases s with
  | zero => simp [ObjectCompositionSeries.factors] at h
  | snoc S ex simple prev =>
    have hz : prev.factors = 0 := by
      have e := congrArg Multiset.card h
      simpa [ObjectCompositionSeries.factors] using e
    have : IsIso S.g := ex.isIso_g_iff.mpr (prev.isZero_of_factors_eq_zero hz)
    simp only [ObjectCompositionSeries.factors, hz, Multiset.cons_zero,
      Multiset.singleton_inj] at h
    obtain ⟨i⟩ := SimpleClass.of_eq_iff.mp h
    exact ⟨asIso S.g ≪≫ i⟩

variable (k : Type*) [Field k] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]

include k in
/-- Equality to a simple class detects an actual isomorphism, even in a
nonsemisimple multiring category. -/
theorem GrothendieckRing.iso_of_eq_simple [MultiringCategory k C] {X Y : C} [Simple Y]
    (h : of X = of Y) : Nonempty (X ≅ Y) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  apply s.iso_of_factors_singleton
  apply Multiset.ext.mpr
  intro i
  apply Nat.cast_injective (R := ℤ)
  rw [← coordinates_count k s i, h, coordinates_of, objectGrothendieckClass_simple,
    Multiset.count_singleton]
  simp [Finsupp.single_apply, eq_comm, apply_ite]

namespace Categorification

variable {k} [RigidCategory C] [SemisimpleMultitensorCategory k C]

/-- A based-ring identification is determined by its labelling of simples. -/
theorem ext_indices {ι A : Type*} [Ring A] {B : BasedRingData ι A}
    {T U : Categorification B k C} (h : T.indices = U.indices) : T = U := by
  have eq : T.ringEquiv.toAddEquiv.toIntLinearEquiv.toLinearMap =
      U.ringEquiv.toAddEquiv.toIntLinearEquiv.toLinearMap := by
    apply B.basis.ext
    intro i
    change T.ringEquiv (B.basis i) = U.ringEquiv (B.basis i)
    rw [T.on_basis, U.on_basis, h]
  have he : T.ringEquiv = U.ringEquiv :=
    RingEquiv.ext fun x => LinearMap.congr_fun eq x
  cases T
  cases U
  congr

variable {G : Type*} [Group G] (T : Categorification (groupRingBased G) k C)

open GrothendieckRing

/-- In a categorification of `ℤ[G]`, the identity labels the tensor unit. -/
def groupRingUnitIso : (T.indices 1).rep ≅ 𝟙_ C := by
  have one : (groupRingBased G).basis 1 = 1 := MonoidAlgebra.one_def.symm
  have eq : of (𝟙_ C) = of (T.indices 1).rep := by
    rw [← T.on_basis, one, map_one, of_unit]
  exact (iso_of_eq_simple k eq).some.symm

/-- Tensor products of labelled representatives realize multiplication in `G`. -/
def groupRingMulIso (g h : G) :
    (T.indices g).rep ⊗ (T.indices h).rep ≅ (T.indices (g * h)).rep := by
  have prod : (groupRingBased G).basis g * (groupRingBased G).basis h =
      (groupRingBased G).basis (g * h) := by
    simp [groupRingBased, groupRingBasis, MonoidAlgebra.single_mul_single]
  apply Nonempty.some
  apply iso_of_eq_simple k
  rw [of_tensor, ← T.on_basis, ← T.on_basis, ← T.on_basis, ← map_mul, prod]

/-- Inversion in the based group ring is the right dual on the labelled simples.
The two inverse-product isomorphisms supply a pairing after adjointification. -/
def groupRingDualIso (g : G) : (T.indices g⁻¹).rep ≅ (T.indices g).repᘁ :=
  rightDualIso
    (exactPairingOfTensorInverse
      (T.groupRingMulIso g g⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ T.groupRingUnitIso).symm
      (T.groupRingMulIso g⁻¹ g ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ T.groupRingUnitIso))
    (RightRigidCategory.rightDual (T.indices g).rep).exact

variable (k) (e : G ≃ SimpleClass C) (u : (e 1).rep ≅ 𝟙_ C)
    (m : ∀ g h : G, (e g).rep ⊗ (e h).rep ≅ (e (g * h)).rep)

/-- Extend the tensor rules on the labelled simples to the integral group ring.
The linear map is the equivalence of bases, so no finite-rank hypothesis is needed. -/
def ofGroupRing : Categorification (groupRingBased G) k C := by
  let f : G →* GrothendieckRing C :=
    { toFun g := of (e g).rep
      map_one' := (of_iso u).trans of_unit
      map_mul' g h := (of_iso (m g h)).symm.trans (of_tensor _ _) }
  let F := MonoidAlgebra.lift ℤ (GrothendieckRing C) G f
  have hb (g : G) : F ((groupRingBased G).basis g) = of (e g).rep :=
    MonoidAlgebra.lift_of f g
  let L := (groupRingBased G).basis.equiv (compositionBasis k) e
  have eq : F.toLinearMap = L.toLinearMap := by
    apply (groupRingBased G).basis.ext
    intro g
    exact (hb g).trans ((compositionBasis_apply k _).symm.trans
      ((groupRingBased G).basis.equiv_apply g (compositionBasis k) e).symm)
  have bij : Function.Bijective F.toLinearMap := eq.symm ▸ L.bijective
  exact ⟨RingEquiv.ofBijective F.toRingHom bij, e, hb⟩

/-- EGNO 4.10.3, the labelled fusion rules. Passage to the basis labels and
extension to the group ring are inverse. The isomorphisms need only exist,
so choosing different maps does not change the categorification. -/
def groupRingEquiv (k : Type*) [Field k] (G : Type*) [Group G] (C : Type*)
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [SemisimpleMultitensorCategory k C] :
    Categorification (groupRingBased G) k C ≃
      {e : G ≃ SimpleClass C // Nonempty ((e 1).rep ≅ 𝟙_ C) ∧
        ∀ g h, Nonempty ((e (g * h)).rep ≅ (e g).rep ⊗ (e h).rep)} where
  toFun T := ⟨T.indices, ⟨T.groupRingUnitIso⟩, fun g h => ⟨(T.groupRingMulIso g h).symm⟩⟩
  invFun x := ofGroupRing k x.val x.property.1.some (fun g h => (x.property.2 g h).some.symm)
  left_inv _ := ext_indices rfl
  right_inv _ := Subtype.ext rfl

end Categorification
end CatLib
