/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:48:53 +08:00
-/
module

public import CatLib.FusionCategory.AnisotropicQuotient
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.FusionCategory.EtaleComponents

/-! # Augmentations and the vacuum multiplicity of an étale algebra

An augmentation picks out one connected factor isomorphic to the trivial
algebra. Thus the number of augmentations is at most the vacuum multiplicity,
with equality precisely for sums of tensor units. The same criterion holds
with Frobenius–Perron dimension in place of the vacuum multiplicity.
An adjunction transports these bounds to maps into the induced algebra.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory CondensableAlgebraClass
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section Augmentations
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]

/-- An augmented connected étale algebra is trivial. -/
theorem IsConnectedEtaleAlgebraObject.isIso_augmentation
    (a : IsConnectedEtaleAlgebraObject k A) (f : Mon.mk A ⟶ Mon.trivial C) :
    IsIso f := by
  let u : Mon.trivial C ⟶ Mon.mk A := default
  have : IsIso ((Mon.forget C).map f) :=
    a.isIso_of_both_ways (vacuum k C) f.hom u.hom
  exact isIso_of_reflects_iso f (Mon.forget C)

/-- Connectedness gives uniqueness of any augmentation. -/
theorem IsConnectedEtaleAlgebraObject.subsingleton_augmentations
    (a : IsConnectedEtaleAlgebraObject k A) :
    Subsingleton (Mon.mk A ⟶ Mon.trivial C) := by
  refine ⟨fun f g => ?_⟩
  have := a.isIso_augmentation f
  exact (cancel_epi (inv f)).mp (Subsingleton.elim _ _)

variable (k)

namespace IsEtaleAlgebraObject

/-- Augmentations inject into the connected factors, and all factors
occur exactly when the carrier is a sum of units. -/
theorem augmentation_embedding (a : IsEtaleAlgebraObject A) :
    ∃ f : (Mon.mk A ⟶ Mon.trivial C) ↪ Fin (Module.finrank k (𝟙_ C ⟶ A)),
      Function.Surjective f ↔ IsSumOfTensorUnits A := by
  obtain ⟨V,m,e,h⟩ := a.connected_components k
  let t := (AlgebraBlock.biproductHomEquiv (D := Mon.trivial C) e
    (fun i => (h i).2) (vacuum k C).2).symm
  let f := fun (p : Mon.mk A ⟶ Mon.trivial C) => (t p).1
  have inj : Function.Injective f := by
    intro x y e
    apply t.injective
    have : ∀ i, Subsingleton (Mon.mk (V i) ⟶ Mon.trivial C) :=
      fun i => (h i).1.subsingleton_augmentations
    exact Sigma.ext e (Subsingleton.helim
      (congrArg (fun j => Mon.mk (V j) ⟶ Mon.trivial C) e) _ _)
  refine ⟨⟨f,inj⟩,?_⟩
  change Function.Surjective f ↔ _
  constructor
  · intro surj
    let p (i) : Mon.mk (V i) ⟶ Mon.trivial C :=
      (show (t (surj i).choose).1 = i from (surj i).choose_spec) ▸ (t (surj i).choose).2
    have : ∀ i, IsIso (p i) := fun i => (h i).1.isIso_augmentation (p i)
    exact ⟨_,⟨e ≪≫ biproduct.mapIso (fun i => (Mon.forget C).mapIso (asIso (p i)))⟩⟩
  intro s i
  obtain ⟨u⟩ := (h i).1.trivial_of_isSumOfTensorUnits
    (s.quotient k (e.hom ≫ biproduct.π V i))
  exact ⟨t.symm ⟨i,u.inv⟩,congrArg Sigma.fst (t.apply_symm_apply ⟨i,u.inv⟩)⟩

theorem finite_augmentations (a : IsEtaleAlgebraObject A) :
    Finite (Mon.mk A ⟶ Mon.trivial C) := by
  obtain ⟨f,_⟩ := a.augmentation_embedding k
  exact Finite.of_injective f f.injective

/-- The number of augmentations is bounded by the vacuum multiplicity. -/
theorem card_augmentations_le_finrank (a : IsEtaleAlgebraObject A) :
    Nat.card (Mon.mk A ⟶ Mon.trivial C) ≤ Module.finrank k (𝟙_ C ⟶ A) := by
  obtain ⟨f,_⟩ := a.augmentation_embedding k
  simpa using Nat.card_le_card_of_injective f f.injective

/-- Equality in the bound by vacuum multiplicity detects sums of units. -/
theorem card_augmentations_eq_finrank_iff (a : IsEtaleAlgebraObject A) :
    Nat.card (Mon.mk A ⟶ Mon.trivial C) = Module.finrank k (𝟙_ C ⟶ A) ↔
      IsSumOfTensorUnits A := by
  obtain ⟨f,h⟩ := a.augmentation_embedding k
  have e := Nat.bijective_iff_injective_and_card f
  simpa [Function.Bijective,f.injective,h] using e.symm

/-- The vacuum multiplicity is bounded by the algebra dimension. -/
theorem finrank_le_fusionFPDim (a : IsEtaleAlgebraObject A) :
    (Module.finrank k (𝟙_ C ⟶ A) : ℝ) ≤ fusionFPDim k A := by
  obtain ⟨V,m,e,h⟩ := a.connected_components k
  rw [fusionFPDim_of_decomposition k e]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => one_le_fusionFPDim_of_nonzero k (V i) (h i).1.not_isZero)

/-- A sharp bound on the number of augmentations, valid also for the zero algebra. -/
theorem card_augmentations_le (a : IsEtaleAlgebraObject A) :
    (Nat.card (Mon.mk A ⟶ Mon.trivial C) : ℝ) ≤ fusionFPDim k A :=
  le_trans (Nat.cast_le.mpr (a.card_augmentations_le_finrank k)) (a.finrank_le_fusionFPDim k)

/-- The bound by Frobenius–Perron dimension is attained exactly when all
connected factors are trivial algebras. -/
theorem card_augmentations_eq_iff (a : IsEtaleAlgebraObject A) :
    (Nat.card (Mon.mk A ⟶ Mon.trivial C) : ℝ) = fusionFPDim k A ↔ IsSumOfTensorUnits A := by
  have e := a.card_augmentations_eq_finrank_iff k
  constructor
  · intro h
    apply e.mp
    exact (a.card_augmentations_le_finrank k).antisymm
      (Nat.cast_le.mp ((a.finrank_le_fusionFPDim k).trans_eq h.symm))
  intro s
  rw [e.mpr s]
  obtain ⟨n,⟨u⟩⟩ := s
  rw [fusionFPDim_of_decomposition k u, (Linear.homCongr k (Iso.refl _) u).finrank_eq,
    CategoryTheory.Semisimple.finrank_hom_biproduct_eq_sum]
  simp [(vacuum k C).2]

end IsEtaleAlgebraObject
end Augmentations

namespace TensorFunctor
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]
    {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R)
    [a.IsMonoidal] {A : Mon C} (et : IsEtaleAlgebraObject A.X)

include a et

/-- Maps of an étale algebra into the induced unit form a finite set,
even without dominance or connectedness. -/
theorem finite_hom_induced :
    Finite (A ⟶ R.mapMon.obj (Mon.trivial D)) := by
  let := F.monObjObj A.X
  have : Finite (F.mapMon.obj A ⟶ Mon.trivial D) := (et.map F).finite_augmentations k
  exact Finite.of_equiv _ (a.mapMon.homEquiv A (Mon.trivial D))

private theorem induced_bound :
    (Nat.card (A ⟶ R.mapMon.obj (Mon.trivial D)) : ℝ) ≤ fusionFPDim k A.X ∧
    ((Nat.card (A ⟶ R.mapMon.obj (Mon.trivial D)) : ℝ) = fusionFPDim k A.X ↔
      tensorKernel F A.X) := by
  let := a.isLeftAdjoint
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let := F.additive_of_preservesBinaryBiproducts
  let := F.monObjObj A.X
  rw [Nat.card_congr (a.mapMon.homEquiv A (Mon.trivial D)).symm,
    ← fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm]
  exact ⟨(et.map F).card_augmentations_le k,(et.map F).card_augmentations_eq_iff k⟩

/-- The number of algebra maps into an induced unit is at most the
dimension of the source algebra. -/
theorem card_hom_induced_le :
    (Nat.card (A ⟶ R.mapMon.obj (Mon.trivial D)) : ℝ) ≤ fusionFPDim k A.X :=
  (induced_bound a et).1

/-- Equality is equivalent to trivialization of the source algebra. -/
theorem card_hom_induced_eq_iff :
    (Nat.card (A ⟶ R.mapMon.obj (Mon.trivial D)) : ℝ) = fusionFPDim k A.X ↔ tensorKernel F A.X :=
  (induced_bound a et).2

/-- A nonzero étale algebra trivialized by a braided tensor functor
maps to its induced unit. Neither dominance nor connectedness is needed. -/
theorem hom_induced_of_isSum (nz : ¬ IsZero A.X) (s : tensorKernel F A.X) :
    Nonempty (A ⟶ R.mapMon.obj (Mon.trivial D)) := by
  have p := fusionFPDim_pos_of_nonzero k A.X nz
  rw [← (card_hom_induced_eq_iff a et).mpr s,Nat.cast_pos] at p
  exact (Nat.card_pos_iff.mp p).1

end TensorFunctor

/-- A nonzero étale algebra supported on the tensor unit admits an augmentation. -/
theorem IsEtaleAlgebraObject.augmentation_of_isSum (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    {A : C} [MonObj A] (a : IsEtaleAlgebraObject A)
    (nz : ¬ IsZero A) (s : IsSumOfTensorUnits A) :
    Nonempty (Mon.mk A ⟶ Mon.trivial C) := by
  obtain ⟨f⟩ := TensorFunctor.hom_induced_of_isSum (k := k) (A := Mon.mk A) Adjunction.id a nz s
  exact ⟨f ≫ Functor.mapMonIdIso.hom.app (Mon.trivial C)⟩

end CatLib
