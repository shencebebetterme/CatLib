/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:11:27 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Simple.Reversal

/-! # Pairing mutually reverse s-simple factors -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem sum_mem_of_negation {I A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    (s : Finset I) (p : I → I) (inj : Function.Injective p) (mem : ∀ i ∈ s, p i ∈ s)
    (f : I → A) (neg : ∀ i ∈ s, f (p i) = - f i)
    (fixed : ∀ i ∈ s, f i = -f i → f i ∈ H) : ∑ i ∈ s, f i ∈ H := by
  let : LinearOrder A := linearOrderOfSTO WellOrderingRel
  let g (x : A) := if x < -x then x else 0
  have perm : s.image p = s :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr mem)
      (Finset.card_image_of_injective _ inj).ge
  have eq : ∑ i ∈ s, g (f (p i)) = ∑ i ∈ s, g (f i) := by
    simpa only [perm] using (Finset.sum_image (f:=fun i => g (f i)) (s:=s) inj.injOn).symm
  suffices ∑ i ∈ s, (f i - g (f i) + g (f (p i))) ∈ H by
    rwa [Finset.sum_add_distrib,Finset.sum_sub_distrib,eq,sub_add_cancel] at this
  apply H.sum_mem
  intro i h
  rw [neg i h]
  rcases lt_trichotomy (f i) (-f i) with l|e|l
  · simp [g,l,l.not_gt]
  · rw [← e,sub_add_cancel]
    exact fixed i h e
  simp [g,l,l.not_gt]

variable (X : Model ℂ) [Fintype (SimpleClass X.C)]
local notation "Sub" => ClosedSimpleClasses ℂ X.C
local notation "E" => centralizer (⊤ : Sub)
local notation "P" => ClosedSimpleClasses.invertibles ℂ X.C
variable {S T : ClosedSimpleClasses ℂ X.C}
variable (e : LinearBraidedEquivalence ℂ X.C X.reverse.C)
abbrev reverseMap : (Sub) ≃o (Sub) := comapEquivalence ℂ e.equiv
local notation "Q" => reverseMap X e

omit [Fintype (SimpleClass X.C)] in
theorem reversal_center : Q (E) = E := by
  have a : (⊤ : ClosedSimpleClasses ℂ X.reverse.C).centralizer = E := by
    rw [X.reverse.transparent_eq,X.transparent_eq]
  have h := comap_centralizer e ⊤
  rw [a,map_top] at h
  exact h

omit [Fintype (SimpleClass X.C)] in
theorem reversal_simple (a : SSimple S) : SSimple (Q S) := by
  have p : Q (P) = P := comap_pointed e
  have z := reversal_center X e
  refine ⟨z.ge.trans ((Q).monotone a.center),fun h => a.nonpointed
    ((Q).le_iff_le.mp (h.trans_eq p.symm)),?_⟩
  intro U m l
  obtain ⟨V,rfl⟩ := (Q).surjective U
  rcases a.simple V ((Q).le_iff_le.mp (z.le.trans m)) ((Q).le_iff_le.mp l) with eq|eq
  · exact .inl ((congrArg (Q) eq).trans z)
  exact .inr (congrArg (Q) eq)

theorem reversal_neg (nt : ¬ HasNontrivialTannakianSubcategory ℂ X.C) (a : SSimple S) :
    pieceClass X nt (Q S) = -pieceClass X nt S := by
  rw [pieceClass_eq X nt (reversal_simple X e a).center,pieceClass_eq X nt a.center,
    ← reverse_class]
  let : Fintype (SimpleClass X.reverse.C) := inferInstanceAs (Fintype (SimpleClass X.C))
  exact of_equivalence (restrict_equiv e S)

theorem reversal_sum (an : IsCompletelyAnisotropic ℂ X.C)
    (r : LinearBraidedEquivalence ℂ X.C X.reverse.C) :
    (∑ S ∈ factors X ⊤, pieceClass X (no_tannakian X an) S) ∈ orderTwo := by
  apply sum_mem_of_negation orderTwo _ (comapEquivalence ℂ r.equiv)
    (comapEquivalence ℂ r.equiv).injective
  · exact fun S h => (mem_factors X).mpr ⟨reversal_simple X r ((mem_factors X).mp h).1,le_top⟩
  · exact fun S h => reversal_neg X r (no_tannakian X an) ((mem_factors X).mp h).1
  exact fun S h => mem_orderTwo X an ((mem_factors X).mp h).1

end CatLib.SuperWitt
