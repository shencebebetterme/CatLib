/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:30:43 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.FiberEquivalence
public import CatLib.TensorCategory.Reconstruction.Invariance
public import CatLib.TensorCategory.Reconstruction.SmallBialgebra
public import CatLib.TensorCategory.Reconstruction.Recovery
public import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory

/-! # The two assignments of EGNO 5.2.3

For the quotient construction use the size of the category of finite-dimensional
representations. The invariance lemma itself allows arbitrary source universes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe w

namespace FiberEnd

variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]
    {D : Type*} [Category* D] [Abelian D] [Linear k D] [FiniteAbelianCategory k D]
    [MonoidalCategory D] (G : D ⥤ ModuleCat.{w} k) [G.Monoidal]

/-- A tensor equivalence over vector spaces induces an isomorphism of bialgebras. -/
theorem isomorphic_of_fiberEquivalent (hF : IsFiberFunctor k F) (hG : IsFiberFunctor k G)
    (h : FiberEquivalent k F G) :
    letI := ofFiberFunctor k F hF
    letI := ofFiberFunctor k G hG
    Nonempty (End F ≃ₐc[k] End G) := by
  let := hF.linear
  let := hG.linear
  let := hF.preservesFiniteLimits
  let := hG.preservesFiniteLimits
  let := hF.finite
  let := hG.finite
  let := F.additive_of_preserves_binary_products
  let := G.additive_of_preserves_binary_products
  let := ofFiberFunctor k F hF
  let := ofFiberFunctor k G hG
  obtain ⟨e, _, m, i, hi⟩ := h
  exact ⟨(pullbackBialgEquiv k F G e i).symm⟩

end FiberEnd

/-- A finite ring category with a specified fiber functor. -/
structure FiberPair (k : Type w) [Field k] where
  C : Type (w + 1)
  [category : Category.{w} C]
  [abelian : Abelian C]
  [linear : Linear k C]
  [finite : FiniteAbelianCategory k C]
  [monoidal : MonoidalCategory C]
  [preadditive : MonoidalPreadditive C]
  [ringCategory : RingCategory k C]
  F : C ⥤ ModuleCat.{w} k
  [tensor : F.Monoidal]
  fiber : IsFiberFunctor k F

namespace FiberPair
attribute [instance] category abelian linear finite monoidal preadditive ringCategory tensor
variable {k : Type w} [Field k]

instance : Setoid (FiberPair k) where
  r P Q := FiberEquivalent k P.F Q.F
  iseqv := {
    refl := fun P => FiberEquivalent.refl k P.F
    symm := FiberEquivalent.symm
    trans := FiberEquivalent.trans }

/-- Equivalence classes of finite ring categories over vector spaces. -/
abbrev Classes (k : Type w) [Field k] := Quotient (inferInstance : Setoid (FiberPair k))

/-- The original bialgebra before resizing. -/
@[instance_reducible] def endStructure (P : FiberPair k) : Bialgebra k (End P.F) :=
  FiberEnd.ofFiberFunctor k P.F P.fiber

attribute [local instance] endStructure

theorem endFinite (P : FiberPair k) : FiniteDimensional k (End P.F) :=
  FiberEnd.finite_of_fiberFunctor k P.F P.fiber

attribute [local instance] endFinite

/-- The forward map sends the pair to its reconstructed bialgebra. -/
def endBialgebra (P : FiberPair k) : FiniteBialgebra k :=
  FiniteBialgebra.ofLarge k (End P.F)

/-- Identify the small representative with the actual endomorphism bialgebra. -/
def endEquiv (P : FiberPair k) : P.endBialgebra.A ≃ₐc[k] End P.F :=
  FiniteBialgebra.shrinkEquiv k (End P.F)

/-- The forward map respects the equivalence relation. -/
theorem endBialgebra_congr {P Q : FiberPair k} (h : P ≈ Q) : P.endBialgebra ≈ Q.endBialgebra := by
  obtain ⟨e⟩ := FiberEnd.isomorphic_of_fiberEquivalent k P.F Q.F P.fiber Q.fiber h
  exact ⟨(P.endEquiv.trans e).trans Q.endEquiv.symm⟩

end FiberPair

namespace FiniteBialgebra
variable {k : Type w} [Field k]

/-- The inverse map equips the finite representation category with its forgetful functor. -/
def representations (A : FiniteBialgebra k) : FiberPair k where
  C := FiniteModuleRep k A.A
  F := FiniteModuleRep.forget k A.A
  fiber := FiniteModuleRep.isFiberFunctor k A.A

/-- Reconstruction of the forgetful functor recovers the original bialgebra. -/
theorem endBialgebra_representations (A : FiniteBialgebra k) :
    A.representations.endBialgebra ≈ A := by
  let := FiberPair.endStructure A.representations
  let := FiberEnd.bialgebra k (FiniteModuleRep.forget k A.A)
  exact ⟨A.representations.endEquiv.trans (FiniteModuleRep.endBialgEquiv k A.A).symm⟩

end FiniteBialgebra
end CatLib
