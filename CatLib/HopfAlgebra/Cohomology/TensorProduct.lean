/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:28:18 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.Families
public import CatLib.HopfAlgebra.ModuleRep.Exterior

/-! # Tensor products of Hopf algebras with finite families of periods

Pull back each family along the corresponding projection. The two
inductive resolutions can then be applied in succession. The leaves are
exterior products of finite projectives, hence finite projectives.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology
open CategoryTheory MonoidalCategory ModuleRep YonedaAlgebra CatLib.Hopf
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k A B H : Type u} [Field k] [Ring A] [Ring B] [Ring H]
    [HopfAlgebra k A] [HopfAlgebra k B] [HopfAlgebra k H]

open Diagonal (restrict restrictUnit restrictTensor)

theorem Resolves.restrict_tensor {ι κ : Type*} {s : ι → TwoStep (𝟙_ (Diagonal k A))}
    {X : Diagonal k A} (h : Resolves s X) (π : H →ₐc[k] A)
    (t : κ → TwoStep (𝟙_ (Diagonal k H))) (j : ι → κ)
    (ht : ∀ i, t (j i) = (s i).map (restrict k π) (restrictUnit k π))
    (M : Diagonal k H)
    (base : ∀ (P : Diagonal k A), [Projective P] →
      [FiniteDimensional k ((Diagonal.forget k A).obj P)] →
      Resolves t ((restrict k π).obj P ⊗ M)) :
    Resolves t ((restrict k π).obj X ⊗ M) := by
  induction h with
  | projective P => exact base P
  | retract p i e _ ih =>
    let F := restrict k π ⋙ tensorRight M
    exact .retract (F.map p) (F.map i) (by rw [← F.map_comp, e, F.map_id]; rfl) ih
  | step i X _ _ a b =>
    refine .step (j i) _ ?_ ?_
    · rw [ht]
      exact a.iso ((tensorIso (restrictTensor k π (s i).P X) (Iso.refl M)) ≪≫ (α_ _ _ _))
    · rw [ht]
      exact b.iso ((tensorIso (restrictTensor k π (s i).Q X) (Iso.refl M)) ≪≫ (α_ _ _ _))

theorem finite_restrict (π : H →ₐc[k] A) (X : Diagonal k A)
    [FiniteDimensional k ((Diagonal.forget k A).obj X)] :
    FiniteDimensional k ((Diagonal.forget k H).obj ((restrict k π).obj X)) :=
  have : Module.Finite k ((ModuleRep.forget k H).obj (pullback k π ((ofModule k A).obj X))) :=
    inferInstanceAs (FiniteDimensional k ((Diagonal.forget k A).obj X))
  Module.Finite.equiv
    ((ModuleRep.forget k H).mapIso (Diagonal.restrictRepIso k π X)).symm.toLinearEquiv

/-- Closure under tensor product, without any cocommutativity condition. -/
theorem HasTensorPeriods.tensor (a : HasTensorPeriods k A) (b : HasTensorPeriods k B) :
    HasTensorPeriods k (A ⊗[k] B) := by
  obtain ⟨ι, _, s, hs⟩ := a
  obtain ⟨κ, _, t, ht⟩ := b
  let π := tensorFst k A B
  let σ := tensorSnd k A B
  let L := restrict k π
  let R := restrict k σ
  let st : ι ⊕ κ → TwoStep (𝟙_ (Diagonal k (A ⊗[k] B))) := Sum.elim
    (fun i => (s i).map L (restrictUnit k π))
    (fun i => (t i).map R (restrictUnit k σ))
  refine ⟨ι ⊕ κ, inferInstance, st, ?_⟩
  refine Resolves.iso ?_ (tensorIso (restrictUnit k π) (restrictUnit k σ) ≪≫ λ_ _)
  refine hs.restrict_tensor π st Sum.inl (fun _ => rfl) _ ?_
  intro P _ _
  refine Resolves.iso ?_ (Diagonal.exteriorComm k A B P _).symm
  refine ht.restrict_tensor σ st Sum.inr (fun _ => rfl) _ ?_
  intro Q _ _
  let := Diagonal.projective_exterior k A B P Q
  let := finite_restrict π P
  let := finite_restrict σ Q
  let := Diagonal.finite_tensor (L.obj P) (R.obj Q)
  exact Resolves.iso (.projective _) (Diagonal.exteriorComm k A B P Q)

end CatLib.HopfCohomology
