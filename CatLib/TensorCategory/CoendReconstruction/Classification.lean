/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:50:09 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.RingFiberPair
public import CatLib.TensorCategory.CoendReconstruction.MonoidalComparison
public import CatLib.HopfAlgebra.ComoduleTensor.CorestrictionMonoidal

/-! # Arbitrary bialgebras and their finite comodules (EGNO 5.4.1(1)) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
universe u

namespace MatrixCoefficient
variable (k : Type u) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D] [MonoidalCategory C] [MonoidalCategory D]
    [EssentiallySmall.{u} C] [EssentiallySmall.{u} D]
    (F : C ⥤ ModuleCat.{u} k) (G : D ⥤ ModuleCat.{u} k) [F.Monoidal] [G.Monoidal]

/-- The classification criterion makes sense across independent universes
for the source categories. The coends exist by 1.10.1. -/
theorem fiberEquivalent_iff (hF : IsFiberFunctor k F) (hG : IsFiberFunctor k G) :
    letI := hF.finite
    letI := hG.finite
    letI := hF.linear
    letI := hG.linear
    letI := hF.preservesFiniteLimits
    letI := hG.preservesFiniteLimits
    letI := F.additive_of_preserves_binary_products
    letI := G.additive_of_preserves_binary_products
    letI := hasCoend F
    letI := hasCoend G
    FiberEquivalent k F G ↔ Nonempty (Coend F ≃ₐc[k] Coend G) := by
  let := hF.finite
  let := hG.finite
  let := hF.linear
  let := hG.linear
  let := hF.preservesFiniteLimits
  let := hG.preservesFiniteLimits
  let := F.additive_of_preserves_binary_products
  let := G.additive_of_preserves_binary_products
  let := hasCoend F
  let := hasCoend G
  constructor
  · rintro ⟨E, _, m, i, hi⟩
    exact ⟨pushBialgEquiv F G E i⟩
  · rintro ⟨e⟩
    exact ((fiberEquivalent k F hF).trans
      (FiniteRightComodule.corestrict_fiberEquivalent k e)).trans (fiberEquivalent k G hG).symm

end MatrixCoefficient

namespace RingFiberPair
attribute [local instance] coendExists finite
variable {k : Type u} [Field k]

theorem comodules_congr {A B : BialgCat.{u} k} (h : IsIsomorphic A B) :
    comodules A ≈ comodules B := by
  obtain ⟨i⟩ := h
  exact FiniteRightComodule.corestrict_fiberEquivalent k i.toBialgEquiv

theorem comodules_coendBialgebra (P : RingFiberPair k) :
    comodules P.coendBialgebra ≈ P :=
  (MatrixCoefficient.fiberEquivalent k P.F P.fiber).symm

/-- EGNO 5.4.1(1). Isomorphism classes of arbitrary bialgebras classify
ring categories equipped with a fiber functor up to tensor equivalence over Vec. -/
def classification (k : Type u) [Field k] : Classes k ≃ BialgebraClasses k where
  toFun := Quotient.map coendBialgebra (fun _ _ => coendBialgebra_congr)
  invFun := Quotient.map comodules (fun _ _ => comodules_congr)
  left_inv := Quotient.ind fun P => Quotient.sound P.comodules_coendBialgebra
  right_inv := Quotient.ind fun H => Quotient.sound ⟨coendComodulesIso H⟩

@[simp] theorem classification_mk (P : RingFiberPair k) :
    classification k ⟦P⟧ = Quotient.mk _ P.coendBialgebra := rfl

@[simp] theorem classification_symm_mk (H : BialgCat.{u} k) :
    (classification k).symm (Quotient.mk _ H) = ⟦comodules H⟧ := rfl

end RingFiberPair
end CatLib
