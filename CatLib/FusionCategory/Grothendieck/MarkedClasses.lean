/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:26:09 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.TensorCategory.CategorificationClasses

/-! # Marked equivalence classes of realizations of a fusion table

Restrict based equivalence of semisimple models to fusion realizations.
The quotient maps onto the tensor classes by dropping the requirement
that an equivalence preserve the chosen labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Realization
open CategoryTheory Categorification
universe u v w

variable (k : Type w) [Field k] {n : ℕ} {t : FusionTable n} {unit dual} (h : t.Laws unit dual)

def markedSetoid : Setoid (Realization.{u,v,w} k h) :=
  Setoid.comap (fun P => (⟨P.C,P.identification⟩ : SemisimpleModel h.basedRingData k))
    (SemisimpleModel.equivalenceRel h.basedRingData k)

theorem markedSetoid_iff (P Q : Realization.{u,v,w} k h) :
    (markedSetoid k h).r P Q ↔ P.identification.BasedEquivalent Q.identification :=
  Iff.rfl

def forgetMarking :
    Quotient (markedSetoid.{u,v} k h) → Quotient (tensorSetoid.{u,v} k h) :=
  Quotient.map id fun _ _ ⟨E,lin,mon,_⟩ => ⟨E,lin,mon⟩

@[simp] theorem forgetMarking_mk (P : Realization.{u,v} k h) :
    forgetMarking k h (Quotient.mk _ P) = Quotient.mk _ P := rfl

theorem forgetMarking_surjective : Function.Surjective (forgetMarking.{u,v} k h) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ P => exact ⟨Quotient.mk _ P,rfl⟩

section Recognition

variable {k h} {I : Type*}

/-- A complete invariant at a single marked realization determines its
unique representative in every section. The models and the realization
may have independent object and morphism universes. -/
theorem existsUnique_based_of_parameter (P : Realization k h)
    (model : I → Realization.{u,v,w} k h)
    {read : Realization.{u,v,w} k h → I} {a : I}
    (section_eq : ∀ i, read (model i) = i)
    (detect : ∀ Q : Realization.{u,v,w} k h, P.identification.BasedEquivalent Q.identification ↔ a = read Q) :
    ∃! i, P.identification.BasedEquivalent (model i).identification := by
  simp only [detect,section_eq]
  exact ⟨a,rfl,fun _ e => e.symm⟩

/-- Forgetting the marking gives a unique tensor representative whenever
tensor equivalences can be chosen to preserve the labels. -/
theorem existsUnique_tensor_of_based {C : Type u} [Category.{v} C] [FusionCategory k C]
    (rep : Nonempty (Categorification h.basedRingData k C))
    (model : I → Realization k h)
    (unique : ∀ P : Realization.{u,v,w} k h,
      ∃! i, P.identification.BasedEquivalent (model i).identification)
    (erase : ∀ (P : Realization.{u,v,w} k h) (i : I),
      P.identification.BasedEquivalent (model i).identification ↔
        TensorCategory.IsTensorEquivalent k P.C (model i).C) :
    ∃! i, TensorCategory.IsTensorEquivalent k C (model i).C := by
  obtain ⟨p⟩ := rep
  exact (existsUnique_congr (erase ⟨C,p⟩)).mp (unique ⟨C,p⟩)

end Recognition

end CatLib.FusionTable.Realization
