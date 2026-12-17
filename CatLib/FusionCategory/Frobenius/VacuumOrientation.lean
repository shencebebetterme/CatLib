/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:47:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LabelTurns
public import CatLib.FusionCategory.Frobenius.VacuumArrows

/-! # The vacuum arrows admit a coherent orientation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory Contraction FusionCenter
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]

def Accepts (S : Choices C) {X Y : C} (A : Mark X) (B : Mark Y) (f : X ⟶ Y) :=
  Signs.Witness (signs A.tag) (signs B.tag)
    (S A.tag B.tag (eqToHom A.eq ≫ f ≫ eqToHom B.eq.symm))


end CatLib.Frobenius.Alexander

namespace CatLib.Frobenius.BraidCoordinates.Pairings
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity FusionMultiplicity.Rules FusionTree
open Contraction Alexander
open scoped Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid line_simple
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} (P : N.RigidForm ℂ) [BraidedCategory P.Space]
    (q : Pairings P) (r : RibbonStructure P.Space) (hn : Normalized P r q)
    (d : ∀ X : P.Space, HasLeftDual X)
    (hd : ∀ i j (e : j = P.dual i), d (P.line i) =
      @HasLeftDual.mk P.Space _ _ (P.line i) (P.line j) (atDual P q j i (dual_eq P i j e)))

include hn hd in
theorem allowed (i j : I) (e : j = P.dual i) :
    Accepts (Turns r d) Mark.unit ((lineMark P i).prod (lineMark P j))
      (atDual P q i j e).coevaluation' ∧
    Accepts (Turns r d) ((lineMark P i).prod (lineMark P j)) Mark.unit
      (atDual P q j i (dual_eq P i j e)).evaluation' := by
  by_cases hi : i = N.unit
  · subst i
    have hj : j = N.unit := e.trans (Vacuum.dual_unit P)
    subst hj
    rw [lineMark_unit,hn.1]
    simp only [Accepts,Mark.prod,Mark.unit,eqToHom_refl,Category.id_comp,Category.comp_id]
    exact ⟨(sign_move (.symm (.right .one))).mono fun _ _ h => .move h,
      (sign_move (.right .one)).mono fun _ _ h => .move h⟩
  · have hj : j ≠ N.unit := by
      intro h
      exact hi ((dual_eq P i j e).trans ((congrArg P.dual h).trans (Vacuum.dual_unit P)))
    rw [lineMark,dite_eq_right hi,lineMark,dite_eq_right hj]
    simp only [Accepts,Mark.prod,Mark.atom,Mark.unit,eqToHom_refl,Category.id_comp,Category.comp_id]
    constructor
    · apply (Signs.Witness.cup Signs.bit).mono
      rintro ⟨⟩ ⟨x,y⟩ (h : (!x) = y)
      subst y
      exact .cup _ _ (hd j i (dual_eq P i j e)) (hd i j e) (hn.2 i j e) x
    · apply (Signs.Witness.cap Signs.bit).mono
      rintro ⟨x,y⟩ ⟨⟩ (h : (!x) = y)
      subst y
      exact .cap _ _ (hd j i (dual_eq P i j e)) (hd i j e) (hn.2 i j e) x

include hn in
theorem admits {cup cap : I → ℂˣ} (hr : Realizes P q cup cap) :
    ∃ a, Admits (VacuumArrows P cup cap) (Turns r a) := by
  obtain ⟨a,ha⟩ := left_labels P q
  refine ⟨a,?_⟩
  intro A B f hf
  cases hf with
  | basic i b =>
    have ht := allowed P q r hn a ha i (P.dual i) rfl
    cases b
    · have h := ht.1
      rw [show atDual P q i (P.dual i) rfl = q i from rfl,(hr i).1] at h
      change Accepts (Turns r a) (lineMark P N.unit)
        ((lineMark P i).prod (lineMark P (P.dual i))) _
      rw [lineMark_unit]
      exact h
    · have h := ht.2
      rw [(hr i).2] at h
      change Accepts (Turns r a) ((lineMark P i).prod (lineMark P (P.dual i)))
        (lineMark P N.unit) _
      rw [lineMark_unit]
      exact h

end CatLib.Frobenius.BraidCoordinates.Pairings
