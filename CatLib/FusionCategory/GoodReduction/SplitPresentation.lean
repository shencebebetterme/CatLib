/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:02:41 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.Existence
public import CatLib.FusionCategory.GoodReduction.SplitDimension

/-! # Presenting a split fusion category over its own field

Number the simple classes and use the actual Hom dimensions to choose the
multiplicity slots. The two unit rules use splitness in place of algebraic
closure. The prescribed double-dual isomorphisms determine an involution
on labels and give the reverse pairing for the vacuum calculation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] {C : Type*} [Category.{0} C] [FusionCategory k C]
    (split : IsSplit k C)

namespace SplitPresentation

include split in
theorem finrank_end (X : C) [Simple X] : Module.finrank k (X ⟶ X) = 1 := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (End X)) (split X)
  rw [← (End.linearEquiv (R := k) (X := X)).finrank_eq,← e.toLinearEquiv.finrank_eq,
    Module.finrank_self]

include split in
theorem finrank_hom (i j : SimpleClass C) [DecidableEq (SimpleClass C)] :
    Module.finrank k (i.rep ⟶ j.rep) = if j = i then 1 else 0 := by
  by_cases he : j = i
  · subst j
    simp [finrank_end split]
  rw [ite_eq_right he]
  have hz (f : i.rep ⟶ j.rep) : f = 0 := by
    by_contra hn
    exact he (SimpleClass.eq_of_nonzero_to_iso_rep (Iso.refl _) f hn).symm
  let : Subsingleton (i.rep ⟶ j.rep) := ⟨fun f g => (hz f).trans (hz g).symm⟩
  exact Module.finrank_zero_of_subsingleton

variable (k) in
def dual (i : SimpleClass C) : SimpleClass C :=
  @SimpleClass.of _ _ _ (i.repᘁ) (simple_rightDual_of_simple k i.rep)

variable (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)

variable (k) in
def dual_iso (i : SimpleClass C) : (dual k i).rep ≅ (i.repᘁ : C) :=
  @SimpleClass.repOfIso _ _ _ _ (simple_rightDual_of_simple k i.rep)

include s in
theorem involutive :
    Function.Involutive (dual (C := C) k) := by
  intro i
  have iso : (dual k (dual k i)).rep ≅ i.rep :=
    dual_iso k _ ≪≫ (dualIso (dual_iso k i)).symm ≪≫ (s i).symm
  simpa using SimpleClass.of_eq_iff.mpr ⟨iso⟩

include split s in
theorem unit_multiplicity (i : SimpleClass C) :
    fusionMultiplicity k (dual k i).rep i.rep (fusionUnitClass k).rep = 1 := by
  rw [fusionMultiplicity_congr k (dual_iso k i) (Iso.refl _) (fusionUnitClassRepIso k)]
  let : ExactPairing (i.repᘁ : C) i.rep := reversePairing (s i)
  unfold fusionMultiplicity
  rw [← (tensorLeftHomLinearEquiv k (𝟙_ C) (i.repᘁ : C) i.rep i.rep).finrank_eq,
    (Linear.homCongr k (ρ_ i.rep) (Iso.refl i.rep)).finrank_eq,finrank_end split]

end SplitPresentation

open SplitPresentation
include split

/-- Extract a rigid presentation without changing the split ground field. -/
def FusionCategory.splitRecouplingPresentation
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) : RecouplingPresentation k C := by
  classical
  let := SimpleClass.fintype k C
  let I := Fin (Fintype.card (SimpleClass C))
  let e : I ≃ SimpleClass C := (Fintype.equivFin _).symm
  let mul (a b c : I) := fusionMultiplicity k (e a).rep (e b).rep (e c).rep
  let m := max 1 (Finset.univ.sup fun p : I × I × I => mul p.1 p.2.1 p.2.2)
  have bound (a b c : I) : mul a b c ≤ m :=
    le_trans (Finset.le_sup (f := fun p : I × I × I => mul p.1 p.2.1 p.2.2)
      (Finset.mem_univ (a,b,c))) (le_max_right _ _)
  let u := e.symm (fusionUnitClass k)
  let r : Fin m := ⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
  have unit : (e u).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply _)) ≪≫ fusionUnitClassRepIso k
  have hl (a c : I) : mul u a c = if a = c then 1 else 0 := by
    unfold mul fusionMultiplicity
    rw [(Linear.homCongr k (Iso.refl _) ((unit ⊗ᵢ Iso.refl _) ≪≫ λ_ _)).finrank_eq,
      finrank_hom split,e.injective.eq_iff]
    by_cases h : a = c <;> simp [h]
  have hr (a c : I) : mul a u c = if a = c then 1 else 0 := by
    unfold mul fusionMultiplicity
    rw [(Linear.homCongr k (Iso.refl _) ((Iso.refl _ ⊗ᵢ unit) ≪≫ ρ_ _)).finrank_eq,
      finrank_hom split,e.injective.eq_iff]
    by_cases h : a = c <;> simp [h]
  let N : Rules I (Fin m) := {
    unit := u
    unitSlot := r
    allows a b c i := decide (i.val < mul a b c)
    unit_left a c i := by by_cases he : a = c <;> simp [hl,he,Fin.ext_iff,r]
    unit_right a c i := by by_cases he : a = c <;> simp [hr,he,Fin.ext_iff,r] }
  have hmul (a b c : I) : mul a b c = Fintype.card {i // N.allows a b c i} := by
    let q : {i // N.allows a b c i} ≃ Fin (mul a b c) :=
      { toFun := fun i => ⟨i.val.val,of_decide_eq_true i.property⟩
        invFun := fun i => ⟨i.castLE (bound a b c),decide_eq_true i.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ((Fintype.card_congr q).trans (Fintype.card_fin _)).symm
  let d (a : I) := e.symm (SplitPresentation.dual k (e a))
  have hd : Function.Involutive d := by
    intro a
    simp only [d,e.apply_symm_apply]
    rw [SplitPresentation.involutive (k := k) s (e a),e.symm_apply_apply]
  have hv (a : I) (i : Fin m) : N.allows (d a) a N.unit i = decide (i = N.unitSlot) := by
    have hm : mul (d a) a u = 1 := by
      simp only [mul,d,u,e.apply_symm_apply]
      exact unit_multiplicity split s (e a)
    change decide (i.val < mul (d a) a u) = decide (i = r)
    simp [hm,Fin.ext_iff,r]
  let P := N.presentationOfMultiplicities k e split hmul
  let := rigidCategoryOfEquivalence P.realization.toAdjunction
  exact {
    I := I
    M := Fin m
    rules := N
    form := P.recoupling.rigidForm d hd hv
    equiv := P.realization
    linear := P.realization_linear
    monoidal := P.realization_monoidal }

end CatLib
