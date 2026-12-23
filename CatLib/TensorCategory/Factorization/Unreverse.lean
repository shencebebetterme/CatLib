/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:13:39 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ReverseTensor

/-! # Reversing the middle tensor product with both endpoints prescribed -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization.Diagram
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
attribute [local instance] Abelian.hasFiniteBiproducts FiniteTensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe v
variable {k : Type v} [Field k] [IsAlgClosed k] {C A : Type*} [Category.{v} A] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]
    (X : Diagram k Cᴹᵒᵖ Aᴹᵒᵖ)

private instance mopEqv (B : Type*) [Category* B] : (mopFunctor B).IsEquivalence :=
  inferInstanceAs (mopEquiv B).functor.IsEquivalence

/-- Unreverse both endpoints while retaining the given order. -/
theorem unreversed_exact : Exact (k:=k) X.reverse.swappedFirst X.swappedFirst := by
  constructor
  · rintro Z ⟨a,⟨u⟩⟩ ⟨c,⟨w⟩⟩
    obtain ⟨n,⟨i⟩⟩ := X.exact.disjoint Z.unmop ⟨mop a,⟨u.unmop⟩⟩ ⟨mop c,⟨w.unmop⟩⟩
    exact ⟨n,⟨i.mop ≪≫ (mopFunctor X.middle).mapBiproduct _⟩⟩
  · intro P hp Q hq Z
    let : Projective (mop P) := ((mopEquiv A).map_projective_iff P).mpr hp
    let : Projective (mop Q) := ((mopEquiv C).map_projective_iff Q).mpr hq
    exact ((mopEquiv X.middle).map_projective_iff _).mpr
      (Projective.of_iso (α_ _ _ _) (X.reverse.exact.exact (mop Q) (mop P) Z.unmop))
  · intro s
    let : Simple s.rep.unmop := simple_obj (unmopEquiv X.middle).functor s.rep
    obtain ⟨c,a,_,_,⟨i⟩⟩ := X.reverse.exact.decompose s.rep.unmop
    exact ⟨a.unmop,c.unmop,s.rep,i.mop.hom,𝟙 _,inferInstance,inferInstance⟩

def unreverse : Diagram k C A where
  middle := X.middleᴹᵒᵖ
  first := X.reverse.swappedFirst
  second := X.swappedFirst
  exact := X.unreversed_exact

end CatLib.FiniteFactorization.Diagram
