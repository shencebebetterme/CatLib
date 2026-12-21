/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:22:36 +08:00
-/
module

public import CatLib.TensorCategory.Center.MoritaRegular
public import CatLib.TensorCategory.Center.PositiveClasses

/-! # Inverse bimodules and the Picard product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open MoritaClasses
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k]

namespace MoritaModule
variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]

omit [IsAlgClosed k] in
private theorem chain {F G H : LinearBraidedEquivalence k (Center C) (Center D)}
    (a : F.Isomorphic G) (b : G.Isomorphic H) : F.Isomorphic H :=
  MonoidallyIsomorphic.trans (G := G.equiv.functor) a b

theorem regular_transport :
    (regular k C).transport.Isomorphic LinearBraidedEquivalence.refl := by
  apply BraidedAutEquivClass.of_eq_iff.mp
  have h := brauerPicard_mk k C (regular k C)
  rw [regular_class,map_one,eq_inv_iff_mul_eq_one,one_mul] at h
  exact h

theorem product_regular (M : MoritaModule k C D) (N : MoritaModule k D C)
    (h : (M.transport.trans N.transport).Isomorphic LinearBraidedEquivalence.refl) :
    Nonempty (BimoduleTensorProduct.{v,max u v} k C D C M.carrier N.carrier C) := by
  apply (regular_iff k C (fun [_] [_] =>
    Nonempty (BimoduleTensorProduct.{v,max u v} k C D C M.carrier N.carrier C))).mp
  apply M.product_of_transport N (regular k C)
  exact chain regular_transport (MonoidallyIsomorphic.symm h)

/-- Realize the inverse braided equivalence. The unit and counit
then yield the two relative products with the actual regular targets. -/
theorem inverse_of_transport (M : MoritaModule k C D) (N : MoritaModule k D C)
    (h : N.transport.Isomorphic M.transport.symm) :
    Nonempty (InverseBimoduleCategories.{v,max u v} k C D M.carrier N.carrier) := by
  have i : M.transport.Isomorphic M.transport := MonoidallyIsomorphic.refl M.transport.equiv.functor
  let := M.transport.equiv.inverseMonoidal
  have a : (M.transport.trans M.transport.symm).Isomorphic LinearBraidedEquivalence.refl :=
    (MonoidallyIsomorphic.unit M.transport.equiv).symm
  have b : (M.transport.symm.trans M.transport).Isomorphic LinearBraidedEquivalence.refl :=
    MonoidallyIsomorphic.counit M.transport.equiv
  obtain ⟨L⟩ := M.product_regular N (chain (i.trans_comp h) a)
  obtain ⟨R⟩ := N.product_regular M (chain (h.trans_comp i) b)
  exact ⟨⟨L,R⟩⟩

theorem exists_inverse (M : MoritaModule k C D) :
    ∃ N : MoritaModule k D C,
      Nonempty (InverseBimoduleCategories.{v,max u v} k C D M.carrier N.carrier) := by
  obtain ⟨N,h⟩ := transport_surjective M.transport.symm
  exact ⟨N,M.inverse_of_transport N h⟩

/-- For endobimodules, the inverse in the group of classes is equivalent
to the simultaneous existence of the two balanced pairings. -/
theorem inv_eq_iff (M N : MoritaModule k C C) :
    (ofModule k C M)⁻¹ = ofModule k C N ↔
      Nonempty (InverseBimoduleCategories.{v,max u v} k C C M.carrier N.carrier) := by
  have t (L K : MoritaModule k C C) :
      ofModule k C L * ofModule k C K = 1 ↔
      Nonempty (BimoduleTensorProduct.{v,max u v} k C C C L.carrier K.carrier C) := by
    rw [← regular_class k C,mul_eq_iff_product]
    exact regular_iff k C (fun [_] [_] =>
      Nonempty (BimoduleTensorProduct.{v,max u v} k C C C L.carrier K.carrier C))
  constructor
  · intro h
    obtain ⟨L⟩ := (t M N).mp (by rw [← h,mul_inv_cancel])
    obtain ⟨R⟩ := (t N M).mp (by rw [← h,inv_mul_cancel])
    exact ⟨⟨L,R⟩⟩
  · rintro ⟨a⟩
    exact inv_eq_of_mul_eq_one_right ((t M N).mpr ⟨a.left⟩)

end MoritaModule

namespace PicardClasses
variable {C : Type u} [Category.{v} C] [FiniteTensorCategory k C] [BraidedCategory C]

theorem mul_eq_iff_product (M N P : PicardModule k C) :
    (Quotient.mk _ M : PicardClasses k C) * (Quotient.mk _ N : PicardClasses k C) =
      Quotient.mk _ P ↔ Nonempty (BimoduleTensorProduct.{v,max u v} k C C C
        M.morita.carrier N.morita.carrier P.morita.carrier) := by
  rw [← (inclusion_injective k C).eq_iff, map_mul,inclusion_mk,inclusion_mk,inclusion_mk]
  exact MoritaClasses.mul_eq_iff_product _ _ _

theorem exists_product (M N : PicardModule k C) :
    ∃ P : PicardModule k C, Nonempty (BimoduleTensorProduct.{v,max u v} k C C C
        M.morita.carrier N.morita.carrier P.morita.carrier) := by
  let a := (Quotient.mk _ M : PicardClasses k C) * (Quotient.mk _ N : PicardClasses k C)
  exact ⟨Quotient.out a,(mul_eq_iff_product _ _ _).mp (Quotient.out_eq a).symm⟩

/-- The inverse can also be chosen among positive modules. -/
theorem exists_inverse {D : Type (max u v)} [Category.{v} D] [FiniteTensorCategory k D]
    [BraidedCategory D] (M : PicardModule k D) :
    ∃ N : PicardModule k D,
      Nonempty (InverseBimoduleCategories.{v,max u v} k D D M.morita.carrier N.morita.carrier) := by
  let x := (Quotient.mk _ M : PicardClasses k D)
  let N := Quotient.out x⁻¹
  refine ⟨N,(MoritaModule.inv_eq_iff _ _).mp ?_⟩
  rw [← inclusion_mk,← inclusion_mk,← map_inv]
  exact congrArg (inclusion k D) (Quotient.out_eq x⁻¹).symm

end PicardClasses
end CatLib
