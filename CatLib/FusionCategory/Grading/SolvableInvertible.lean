/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:02:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CyclicCentralUnit
public import CatLib.FusionCategory.Grading.RankOneComponents
public import CatLib.FusionCategory.Center.EquivalentDimensions

/-! # A nontrivial solvable category has a nontrivial invertible object

Transport a central character from the cyclically nilpotent Morita
partner. If it becomes the unit on forgetting the half-braiding, the
resulting faithful cyclic grading allows induction on the rank. When
the neutral category is trivial, every simple is already invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [FusionCategory k C]

namespace FusionGrading
variable [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

/-- A nontrivial faithful grading has smaller neutral rank. -/
theorem neutral_rank_lt [Nontrivial G] (hf : γ.IsFaithful) :
    Nat.card (SimpleClass (γ.Component 1)) < Nat.card (SimpleClass C) := by
  let := SimpleClass.fintype k (γ.Component 1)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let e := γ.componentSimpleEquiv 1
  apply Fintype.card_lt_of_injective_not_surjective (Subtype.val ∘ e)
    (Subtype.val_injective.comp e.injective)
  intro surj
  obtain ⟨g,ne⟩ := exists_ne (1 : G)
  obtain ⟨i,rfl⟩ := hf g
  obtain ⟨j,rfl⟩ := surj i
  exact ne (e j).property

/-- If the unit is the only neutral simple, the dimension formula and
rank bound show that every simple is invertible. -/
theorem pointed_of_trivial_neutral [Finite G] (hf : γ.IsFaithful)
    (h : fusionGlobalFPDim (C := γ.Component 1) k = 1) : IsPointedTensorCategory (C := C) := by
  let := Fintype.ofFinite G
  let e := γ.componentSimpleEquiv 1
  have one := (fusionGlobalFPDim_eq_one_iff_unitClass k).mp h
  have uniq (i : SimpleClass C) (hi : γ.degree i = 1) : i = fusionUnitClass k := by
    let x : {j // γ.degree j = 1} := ⟨i,hi⟩
    let y : {j // γ.degree j = 1} := ⟨fusionUnitClass k, γ.degree_unit⟩
    exact congrArg Subtype.val (show x = y from
      e.symm.injective ((one _).trans (one _).symm))
  let B := fusionBasedRingData (C := C) k
  apply (γ.bijective_and_pointed k hf _).2
  rw [fusionGlobalFPDim_eq_basedRing, B.globalFPDim_eq_card_mul_neutral γ
    (fusionBasedRingData_isFusion k).2 hf]
  suffices u : B.componentFPDim γ 1 = 1 by rw [u, mul_one]
  rw [BasedRingData.componentFPDim, Finset.sum_eq_single (fusionUnitClass k)]
  · rw [ite_eq_left γ.degree_unit]
    change (fusionBasedRingData k).fpDim
      (fusionClassBasis k (fusionUnitClass (C := C) k)) ^ 2 = _
    rw [← fusionObjectClass_rep, ← fusionFPDim_eq_basedRing,
      fusionFPDim_iso k (fusionUnitClassRepIso k), fusionFPDim_unit, one_pow]
  · exact fun i _ ne => ite_eq_right (fun h => ne (uniq i h))
  · simp
end FusionGrading

variable [CharZero k]
/-- The central invertible at the last nontrivial layer survives any
Morita equivalence. -/
theorem IsSolvableFusion.exists_central_invertible (h : IsSolvableFusion k C)
    (nt : fusionGlobalFPDim (C := C) k ≠ 1) :
    ∃ Z : Center C, IsTensorInvertible Z ∧ ¬ Nonempty (Z ≅ 𝟙_ (Center C)) := by
  obtain ⟨P,t,z⟩ := h
  obtain ⟨E⟩ := z.symm.nonempty_linearBraidedEquivalence
  have eq := FusionCenter.globalFPDim_of_center_equivalence k E.equiv
  obtain ⟨Z,inv,ne⟩ := t.exists_central_invertible k (eq.symm ▸ nt)
  let F := E.equiv.functor
  refine ⟨F.obj Z, inv.map F, ?_⟩
  rintro ⟨e⟩
  exact ne ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩

/-- EGNO 9.8.5(iii). Every solvable fusion category other than Vec
contains a nontrivial invertible object. -/
theorem IsSolvableFusion.exists_invertible (h : IsSolvableFusion k C)
    (nt : fusionGlobalFPDim (C := C) k ≠ 1) :
    ∃ X : C, IsTensorInvertible X ∧ ¬ Nonempty (X ≅ 𝟙_ C) := by
  generalize hn : Nat.card (SimpleClass C) = n
  induction n using Nat.strong_induction_on generalizing C with
  | h n ih =>
    let := SimpleClass.fintype k C
    obtain ⟨Z,inv,ne⟩ := h.exists_central_invertible nt
    by_cases unit : Nonempty (Z.1 ≅ 𝟙_ C)
    · obtain ⟨H,_,_,_,γ,hf⟩ :=
        TensorIdentityAut.exists_cyclic_grading_of_unit_lift k Z unit.some ne
      let I := (γ.component k C 1).ι
      by_cases small : fusionGlobalFPDim (C := γ.Component 1) k = 1
      · have pointed := γ.pointed_of_trivial_neutral hf small
        obtain ⟨i,ni⟩ := not_forall.mp (mt (fusionGlobalFPDim_eq_one_iff_unitClass k).mpr nt)
        refine ⟨i.rep,pointed _ inferInstance,?_⟩
        rintro ⟨e⟩
        apply ni
        simpa only [SimpleClass.of_rep] using
          SimpleClass.of_eq_iff.mpr ⟨e ≪≫ (fusionUnitClassRepIso k).symm⟩
      · have lt : Nat.card (SimpleClass (γ.Component 1)) < n := hn ▸ γ.neutral_rank_lt hf
        obtain ⟨Y,y,t⟩ := ih _ lt (h.of_full I) small rfl
        refine ⟨I.obj Y,y.map I,?_⟩
        rintro ⟨e⟩
        exact t ⟨I.preimageIso (e ≪≫ Functor.Monoidal.εIso I)⟩
    · exact ⟨Z.1,inv.map (Center.forget C),unit⟩

end CatLib
