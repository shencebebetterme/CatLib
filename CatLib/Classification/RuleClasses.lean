/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:16:37 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.Entry
public import CatLib.FusionCategory.Grothendieck.RulesEquiv
public import CatLib.FusionCategory.Grothendieck.RealizationClasses

/-! # Quotients of disjoint families of realizations

A catalog of pairwise nonisomorphic fusion rules separates tensor
equivalence classes. This gives a common decomposition principle for
tensor, braided and ribbon classifications.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000


/-- A map that detects equivalence and hits each class induces an equivalence
of the two quotients. Full surjectivity on representatives is unnecessary. -/
def quotientEquivOfCover {X Y : Type*} (s : Setoid X) (r : Setoid Y) (f : Y → X)
    (same : ∀ a b, r.r a b ↔ s.r (f a) (f b))
    (cover : ∀ x : X, ∃ a, s.r (f a) x) : Quotient r ≃ Quotient s := by
  refine Equiv.ofBijective (Quotient.map f (fun a b => (same a b).mp)) ⟨?_,?_⟩
  · intro a b h
    obtain ⟨a,rfl⟩ := Quotient.exists_rep a
    obtain ⟨b,rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound ((same a b).mpr (Quotient.exact h))
  · intro x
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    obtain ⟨a,w⟩ := cover x
    exact ⟨Quotient.mk _ a,Quotient.sound w⟩

/-- Assemble row classifications whose equivalences agree with the ambient
relation. The inverse sends a row class to its ambient class. -/
def quotientEquivSigma {ι X : Type*} {Y : ι → Type*}
    (s : Setoid X) (r : ∀ i, Setoid (Y i)) (f : ∀ i, Y i → X)
    (same : ∀ i a b, (r i).r a b ↔ s.r (f i a) (f i b))
    (separate : ∀ i j a b, s.r (f i a) (f j b) → i = j)
    (cover : ∀ x : X, ∃ i a, s.r (f i a) x) :
    Quotient s ≃ Σ i, Quotient (r i) := by
  let g : (Σ i, Quotient (r i)) → Quotient s :=
    fun p => Quotient.map (f p.1) (fun a b => (same p.1 a b).mp) p.2
  refine (Equiv.ofBijective g ⟨?_,?_⟩).symm
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    obtain ⟨a,rfl⟩ := Quotient.exists_rep a
    obtain ⟨b,rfl⟩ := Quotient.exists_rep b
    have eq : s.r (f i a) (f j b) := Quotient.exact h
    obtain rfl := separate i j a b eq
    exact congrArg (Sigma.mk i) (Quotient.sound ((same i a b).mpr eq))
  · intro x
    obtain ⟨x,rfl⟩ := Quotient.exists_rep x
    obtain ⟨i,a,w⟩ := cover x
    exact ⟨⟨i,Quotient.mk _ a⟩,Quotient.sound w⟩

namespace FusionTable.Entry
variable {ι : Type*} (rows : ι → Entry)

/-- Distinct rows are not relabelings of each other. -/
def Separated : Prop := ∀ i j, Relabels (rows i).table (rows j).table → i = j

variable {a b : Entry}

/-- Tensor equivalence already implies that the tables are relabelings. -/
theorem relabels_of_tensor
    (P : Realization ℂ a.laws) (Q : Realization ℂ b.laws)
    (w : TensorCategory.IsTensorEquivalent ℂ P.C Q.C) : Relabels a.table b.table := by
  let := SimpleClass.fintype ℂ P.C
  let := SimpleClass.fintype ℂ Q.C
  have p := (categorification_iff_relabels ℂ a.laws).mp ⟨P.identification⟩
  have q := (categorification_iff_relabels ℂ b.laws).mp ⟨Q.identification⟩
  obtain ⟨E,m,h,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ P.C Q.C).mp w
  exact p.symm.trans ((FusionRulesEquiv.nonempty_iff_relabels.mp
    ⟨FusionRulesEquiv.ofEquivalence ℂ E⟩).trans q)

/-- A braided equivalence induces the same relabeling after forgetting structure. -/
theorem relabels_of_braided
    (P : BraidedRealization ℂ a.laws) (Q : BraidedRealization ℂ b.laws)
    (E : LinearBraidedEquivalence ℂ P.C Q.C) : Relabels a.table b.table :=
  relabels_of_tensor P.toRealization Q.toRealization
    ((TensorCategory.isBraidedEquivalent_iff_nonempty ℂ P.C Q.C).mpr ⟨E⟩).isTensorEquivalent

end FusionTable.Entry
end CatLib
