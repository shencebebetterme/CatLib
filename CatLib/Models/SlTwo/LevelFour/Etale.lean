/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:20:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.Models.SlTwo.Four
public import CatLib.Models.SlTwo.GaloisExtensions
public import CatLib.Models.SlTwo.LevelFour.Ribbon

/-! # Condensations of every braided realization of the level-four rule

The vacuum and the regular order-two boson are the two classes.
The latter has four simple right modules and three simple local modules.
The model comparison takes the algebra to the regular boson and the
local category to the same Galois conjugate of its standard condensation.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory CondensableAlgebraClass
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts SU2.Four.regular
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (e : Weight 4 ≃ SimpleClass C) (h : categoryTable ℂ e = table 4)

private theorem rank_card : Nat.card {r // SU2.IsExtensionRank 4 r} = 2 := by
  let v : {r // SU2.IsExtensionRank 4 r} := ⟨5,Or.inl rfl⟩
  let d : {r // SU2.IsExtensionRank 4 r} := ⟨4,by decide⟩
  apply (Nat.card_eq_two_iff' v).mpr
  refine ⟨d,fun e => (by decide : (4 : ℕ) ≠ 5) (congrArg Subtype.val e),?_⟩
  rintro ⟨r,hr⟩ ne
  have n : r ≠ 5 := fun z => ne (Subtype.ext z)
  apply Subtype.ext
  change r = 4
  unfold SU2.IsExtensionRank at hr
  omega

private theorem proper_regular (B : Mon (SU2 4)) (hb : IsConnectedEtaleAlgebraObject ℂ B.X)
    (ne : ¬ Nonempty (Mon.trivial (SU2 4) ≅ B)) :
    Nat.card (SimpleClass (RightModules B.X)) = 4 ∧ Nonempty (B ≅ Mon.mk SU2.Four.T) := by
  have r : SU2.IsExtensionRank 4 (Nat.card (SimpleClass (RightModules B.X))) :=
    (SU2.extension_classifiedBy_rank 4).allowed ⟨B,hb⟩
  have nv : Nat.card (SimpleClass (RightModules B.X)) ≠ 5 :=
    fun eq => ne (SU2.vacuum_unique B hb eq)
  have d : Nat.card (SimpleClass (RightModules B.X)) = 4 := by
    unfold SU2.IsExtensionRank at r
    omega
  exact ⟨d,SU2.Boson.unique 1 (by decide) B hb d⟩

include h

private theorem recoupling :
    ∃ σ : ℂ ≃+* ℂ, Nonempty (Witt.Model.ComparisonFrom ((SU2.wittModel 4).conjugate σ) C) := by
  let M := SU2.data 4
  obtain ⟨σ,E,_⟩ := braided_model e h M.labels M.categoryTable_eq
  exact ⟨σ,⟨E⟩⟩

/-- The possible ranks of right modules are precisely four and five.
Two algebra objects of the same right-module rank are isomorphic as algebras. -/
theorem etale_classifiedBy_rank :
    ClassifiedBy (isIsomorphicSetoid (condensableAlgebras ℂ C).FullSubcategory)
      (fun A => Nat.card (SimpleClass (RightModules A.obj.X))) (SU2.IsExtensionRank 4) := by
  obtain ⟨σ,⟨E⟩⟩ := recoupling e h
  exact SU2.galoisExtension_classifiedBy_rank σ E

theorem card_etale : Nat.card (CondensableAlgebraClass ℂ C) = 2 :=
  (Nat.card_congr (etale_classifiedBy_rank e h).classesEquiv).trans rank_card

theorem unique_proper : ∃! x : CondensableAlgebraClass ℂ C, x ≠ ⊥ :=
  (Nat.card_eq_two_iff' ⊥).mp (card_etale e h)

/-- A common scalar conjugation realizes the original category, its
nontrivial connected étale algebra and its local module category. -/
theorem proper_model {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    letI := ha.1.1
    Nat.card (SimpleClass (RightModules A)) = 4 ∧
    ∃ (σ : ℂ ≃+* ℂ) (E : Witt.Model.ComparisonFrom ((SU2.wittModel 4).conjugate σ) C),
      Nonempty ((SU2.wittModel 4).imageAlgebra σ E A ≅ Mon.mk SU2.Four.T) ∧
      Nonempty (Witt.Model.ComparisonFrom (SU2.Four.loc.conjugate σ) (LocalModules A)) := by
  let := ha.1.1
  obtain ⟨σ,⟨E⟩⟩ := recoupling e h
  let X := SU2.wittModel 4
  obtain ⟨rank,⟨i⟩⟩ := proper_regular (X.imageAlgebra σ E A) (X.image_etale σ E ha)
    (mt (X.image_trivial_iff σ E ha).mp ne)
  exact ⟨(X.image_rank σ E A).symm.trans rank,σ,E,⟨i⟩,
    ⟨X.localEquiv σ E ha SU2.Four.etale i⟩⟩


omit h in
private theorem galois_dim (X : Witt.Model ℂ) (σ : ℂ ≃+* ℂ)
    (F : Witt.Model.ComparisonFrom (X.conjugate σ) C) :
    fusionGlobalFPDim (C := C) ℂ = fusionGlobalFPDim (C := X.C) ℂ :=
  (fusionGlobalFPDim_equivalence ℂ F.equiv).trans (conjugate_globalFPDim (C := X.C) σ)

/-- The non-vacuum algebra has dimension two. Its local category is
nondegenerate and pointed, of rank and Frobenius–Perron dimension three. -/
theorem proper_condensation {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    letI := LocalModules.braidedFusion ℂ A ha
    letI := (LocalModules.braidedFusion ℂ A ha).rigid
    fusionFPDim ℂ A = 2 ∧ Nat.card (SimpleClass (RightModules A)) = 4 ∧
      fusionGlobalFPDim (C := LocalModules A) ℂ = 3 ∧ Nat.card (SimpleClass (LocalModules A)) = 3 ∧
      IsPointedTensorCategory (C := LocalModules A) ∧ IsMugerNondegenerate (LocalModules A) := by
  let := ha.1.1
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  let := SimpleClass.fintype ℂ (LocalModules A)
  obtain ⟨rank,σ,E,_,⟨F⟩⟩ := proper_model e h ha ne
  have total : fusionGlobalFPDim (C := C) ℂ = 12 :=
    (galois_dim (SU2.wittModel 4) σ E).trans SU2.Four.total
  have dim : fusionGlobalFPDim (C := LocalModules A) ℂ = 3 :=
    (galois_dim SU2.Four.loc σ F).trans SU2.Four.local_dim
  have pt := FusionGrading.pointed_of_prime_globalFPDim (C := LocalModules A)
    (by decide : Nat.Prime 3) (by simpa using dim)
  have nd := nondegenerate e h
  refine ⟨?_,rank,dim,?_,pt,LocalModules.nondegenerate ℂ A ha nd⟩
  · have eq := LocalModules.globalFPDim ℂ A ha nd
    have pos := fusionFPDim_pos_of_nonzero ℂ A ha.not_isZero
    rw [dim,total,eq_div_iff (by positivity : fusionFPDim ℂ A ^ 2 ≠ 0)] at eq
    nlinarith
  · rw [Nat.card_eq_fintype_card]
    exact_mod_cast ((pointed_iff_globalFPDim_eq_rank ℂ).mp pt).symm.trans dim

end CatLib.SlTwo.LevelFour
