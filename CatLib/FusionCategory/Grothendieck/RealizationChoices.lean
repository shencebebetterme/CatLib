/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:18:51 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.ForgetRealization
public import CatLib.FusionCategory.Finiteness.PointedRank

/-! # Fibers of the forgetful maps on realizations

On a fixed tensor category two braidings are identified when a linear tensor
autoequivalence carries one to the other. The resulting classes form exactly
the fiber of the map forgetting the braiding. The analogous statement for
ribbons holds both with a fixed braiding and with a varying one.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- A list of objects covering a fiber, compared in the ambient relation. -/
def quotientFiberEquiv {X Y Z : Type*} (s : Setoid Y) (F : Quotient s → X)
    (a : X) (m : Z → Y) (hm : ∀ z, F (Quotient.mk s (m z)) = a)
    (cover : ∀ y, F (Quotient.mk s y) = a → ∃ z, s.r (m z) y) :
    Quotient (s.comap m) ≃ {q : Quotient s // F q = a} := by
  let f := Quotient.map m (fun _ _ h => h) (sa := s.comap m) (sb := s)
  have hf (q) : F (f q) = a := Quotient.inductionOn q hm
  refine Equiv.ofBijective (fun q => ⟨f q,hf q⟩) ⟨?_,?_⟩
  · intro q q' h
    obtain ⟨z,rfl⟩ := Quotient.exists_rep q
    obtain ⟨z',rfl⟩ := Quotient.exists_rep q'
    exact Quotient.sound (Quotient.exact (congrArg Subtype.val h) :
      s.r (m z) (m z'))
  · rintro ⟨q,hq⟩
    obtain ⟨y,rfl⟩ := Quotient.exists_rep q
    obtain ⟨z,h⟩ := cover y hq
    exact ⟨Quotient.mk _ z, Subtype.ext (Quotient.sound h)⟩

variable {k : Type*} [Field k] {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}

namespace Realization
variable (P : Realization k h)

def withBraiding (b : BraidedCategory P.C) : BraidedRealization k h :=
  BraidedRealization.mk P (braiding := b)

def withRibbon (r : RibbonChoices P.C) : RibbonRealization k h :=
  ⟨P.withBraiding r.1, r.2⟩

/-- Braiding choices modulo tensor autoequivalence on the fixed category. -/
def braidingSetoid : Setoid (BraidedCategory P.C) :=
  (BraidedRealization.braidedSetoid k h).comap P.withBraiding

/-- Simultaneous braiding and ribbon choices modulo tensor autoequivalence. -/
def ribbonChoiceSetoid : Setoid (RibbonChoices P.C) :=
  (RibbonRealization.ribbonSetoid k h).comap P.withRibbon

def braidingClasses :
    Quotient P.braidingSetoid ≃ {q // BraidedRealization.forgetBraiding k h q =
      Quotient.mk (tensorSetoid k h) P} := by
  refine quotientFiberEquiv _ _ _ P.withBraiding (fun _ => rfl) ?_
  intro Q hQ
  have e : IsTensorEquivalent k P.C Q.C :=
    (tensorSetoid_iff P Q.toRealization).mp (Quotient.exact hQ.symm)
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp e
  obtain ⟨b,⟨br⟩⟩ := exists_braidingChoice E.functor
  exact ⟨b,⟨{ equiv := E, braided := br, additive := a, linear := l }⟩⟩

/-- A tensor category admits a braiding exactly when its equivalence
class lies in the image of the braided forgetful map. -/
theorem braidable_iff :
    Nonempty (BraidedCategory P.C) ↔ ∃ q, BraidedRealization.forgetBraiding k h q =
      Quotient.mk (tensorSetoid k h) P := by
  constructor
  · rintro ⟨b⟩
    exact ⟨Quotient.mk _ (P.withBraiding b),rfl⟩
  · rintro ⟨q,e⟩
    exact ⟨(P.braidingClasses.symm ⟨q,e⟩).out⟩

def ribbonChoiceClasses :
    Quotient P.ribbonChoiceSetoid ≃ {q // BraidedRealization.forgetBraiding k h
      (RibbonRealization.forgetRibbon k h q) = Quotient.mk (tensorSetoid k h) P} := by
  refine quotientFiberEquiv _ (fun q => BraidedRealization.forgetBraiding k h
    (RibbonRealization.forgetRibbon k h q)) _ P.withRibbon (fun _ => rfl) ?_
  intro Q hQ
  have e : IsTensorEquivalent k P.C Q.C :=
    (tensorSetoid_iff P Q.toRealization).mp (Quotient.exact hQ.symm)
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp e
  obtain ⟨r,⟨br⟩,t⟩ := exists_ribbonChoices Q.ribbon E.functor
  exact ⟨r,{ equiv := E, braided := br, additive := a, linear := l },t⟩

end Realization

namespace BraidedRealization
variable (P : BraidedRealization k h)

/-- Ribbons modulo braided autoequivalence with the braiding held fixed. -/
def ribbonChoiceSetoid : Setoid (RibbonStructure P.C) :=
  (RibbonRealization.ribbonSetoid k h).comap (fun r : RibbonStructure P.C => ⟨P,r⟩)

def ribbonChoiceClasses :
    Quotient P.ribbonChoiceSetoid ≃ {q // RibbonRealization.forgetRibbon k h q =
      Quotient.mk (braidedSetoid k h) P} := by
  refine quotientFiberEquiv (RibbonRealization.ribbonSetoid k h) (RibbonRealization.forgetRibbon k h)
    (Quotient.mk _ P) (fun r : RibbonStructure P.C => ⟨P,r⟩) (fun _ => rfl) ?_
  intro Q hQ
  obtain ⟨E⟩ := (show Nonempty (LinearBraidedEquivalence k P.C Q.C) from
    Quotient.exact (s := braidedSetoid k h) hQ.symm)
  exact ⟨Q.ribbon.pullback E.equiv.functor,E,Q.ribbon.map_pullback E.equiv.functor⟩

end BraidedRealization
end CatLib.FusionTable
