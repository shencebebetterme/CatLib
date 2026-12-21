/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:33:56 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.OppositeEndpoint

/-! # Reversing the tensor product and exchanging the two factors -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe v
attribute [local instance] Abelian.hasFiniteBiproducts FiniteTensorCategory.reverseTensor

variable {k : Type v} [Field k] [IsAlgClosed k] {C A : Type*} [Category.{v} A] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]

namespace Diagram
variable (X : Diagram k Cᴹᵒᵖ A)

private instance mopEqv (B : Type*) [Category* B] : (mopFunctor B).IsEquivalence :=
  inferInstanceAs (mopEquiv B).functor.IsEquivalence

private instance unmopEqv (B : Type*) [Category* B] : (unmopFunctor B).IsEquivalence :=
  inferInstanceAs (unmopEquiv B).functor.IsEquivalence

/-- The old second factor, with both tensor orders reversed. -/
def swappedFirst : C ⥤ X.middleᴹᵒᵖ :=
  mopFunctor C ⋙ X.second ⋙ mopFunctor X.middle

open Functor.LaxMonoidal in
instance : X.swappedFirst.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := (Functor.Monoidal.εIso X.second).mop
  μIso c d := (Functor.Monoidal.μIso X.second (mop d) (mop c)).mop
  μIso_hom_natural_left := fun f d => congrArg Quiver.Hom.mop (μ_natural_right X.second (mop d) f.mop)
  μIso_hom_natural_right := fun c g => congrArg Quiver.Hom.mop (μ_natural_left X.second g.mop (mop c))
  associativity := fun c d e => congrArg Quiver.Hom.mop
    (associativity_inv X.second (mop e) (mop d) (mop c))
  left_unitality := fun c => congrArg Quiver.Hom.mop (right_unitality X.second (mop c))
  right_unitality := fun c => congrArg Quiver.Hom.mop (left_unitality X.second (mop c)) }

instance : X.swappedFirst.Additive := by unfold swappedFirst; infer_instance
instance : X.swappedFirst.Full := by unfold swappedFirst; infer_instance

instance : IsTensorFunctor k X.swappedFirst := by
  let := TensorFunctor.limits k (F := X.second)
  let := TensorFunctor.colimits k (F := X.second)
  let : X.swappedFirst.Faithful := by unfold swappedFirst; infer_instance
  let : X.swappedFirst.Linear k := by unfold swappedFirst; infer_instance
  let : PreservesFiniteLimits X.swappedFirst := by unfold swappedFirst; infer_instance
  let : PreservesFiniteColimits X.swappedFirst := by unfold swappedFirst; infer_instance
  exact { exactSeq := fun _ h => h.map_of_exact _ }

instance : (reversedFunctor X.first).Additive := by unfold reversedFunctor; infer_instance
instance : (reversedFunctor X.first).Full := by unfold reversedFunctor; infer_instance

instance : IsTensorFunctor k (reversedFunctor X.first) := by
  let := TensorFunctor.limits k (F := X.first)
  let := TensorFunctor.colimits k (F := X.first)
  let : (reversedFunctor X.first).Faithful := by unfold reversedFunctor; infer_instance
  let : (reversedFunctor X.first).Linear k := by unfold reversedFunctor; infer_instance
  let : PreservesFiniteLimits (reversedFunctor X.first) := by unfold reversedFunctor; infer_instance
  let : PreservesFiniteColimits (reversedFunctor X.first) := by unfold reversedFunctor; infer_instance
  exact { exactSeq := fun _ h => h.map_of_exact _ }

/-- Reversal preserves the two-sided projectivity test, the entire
intersection and generation by products. -/
theorem swapped_exact : Exact (k := k) X.swappedFirst (reversedFunctor X.first) := by
  constructor
  · rintro Z ⟨c,⟨u⟩⟩ ⟨a,⟨w⟩⟩
    obtain ⟨n,⟨i⟩⟩ := X.exact.disjoint Z.unmop ⟨a.unmop,⟨w.unmop⟩⟩ ⟨mop c,⟨u.unmop⟩⟩
    exact ⟨n,⟨i.mop ≪≫ (mopFunctor X.middle).mapBiproduct _⟩⟩
  · intro P hp Q hq Z
    let : Projective (mop P) := ((mopEquiv C).map_projective_iff P).mpr hp
    let : Projective Q.unmop := ((unmopEquiv A).map_projective_iff Q).mpr hq
    exact ((mopEquiv X.middle).map_projective_iff _).mpr
      (Projective.of_iso (α_ _ _ _) (X.exact.exact Q.unmop (mop P) Z.unmop))
  · intro s
    let : Simple s.rep.unmop := simple_obj (unmopEquiv X.middle).functor s.rep
    obtain ⟨a,c,_,_,⟨i⟩⟩ := X.exact.decompose s.rep.unmop
    exact ⟨c.unmop,mop a,s.rep,i.mop.hom,𝟙 _,inferInstance,inferInstance⟩

def swapTensor : Diagram k Aᴹᵒᵖ C where
  middle := X.middleᴹᵒᵖ
  first := X.swappedFirst
  second := reversedFunctor X.first
  exact := X.swapped_exact

end Diagram

end CatLib.FiniteFactorization
