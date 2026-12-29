/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:18:05 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.TensorCategory.CategorificationClasses
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Markings of a fusion category by a fixed fusion table

A linear tensor equivalence transports a chosen numbering. If the table
admits only the identity permutation, an arbitrary equivalence already
carries each labelled simple to the simple with the same label. The
marked and unmarked equivalence relations then agree.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n : ℕ} {t : FusionTable n} {u d} {k : Type*} [Field k]
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]

/-- Every simultaneous permutation preserving all structure constants
fixes each label. -/
def HasTrivialAutomorphisms (t : FusionTable n) : Prop :=
  ∀ p : Equiv.Perm (Fin n), (∀ i j a, t (p i) (p j) (p a) = t i j a) → ∀ i, p i = i

instance (t : FusionTable n) : Decidable t.HasTrivialAutomorphisms := by
  letI : Fintype (Equiv.Perm (Fin n)) := fintypePerm
  unfold HasTrivialAutomorphisms
  infer_instance

theorem HasTrivialAutomorphisms.numbering_unique (h : t.HasTrivialAutomorphisms)
    {e f : Fin n ≃ SimpleClass C} (he : categoryTable k e = t) (hf : categoryTable k f = t) :
    e = f := by
  let p := e.trans f.symm
  have mul (i j a : Fin n) : t (p i) (p j) (p a) = t i j a := by
    conv_lhs => rw [← hf]
    rw [← he]
    simp [categoryTable,p]
  ext i
  exact f.symm_apply_eq.mp (h p mul i)

namespace Laws
variable (l : t.Laws u d) [IsAlgClosed k]
    (P : Categorification l.basedRingData k C) (Q : Categorification l.basedRingData k D)

theorem marking_table : categoryTable k P.indices = t := by
  let := SimpleClass.fintype k C
  exact Realization.categoryTable_indices (⟨C,P⟩ : Realization k l)

theorem marking_unit : P.indices u = fusionUnitClass k := by
  let := SimpleClass.fintype k C
  have h := (categoryTable_laws k P.indices).1 u u
  rw [l.marking_table P,l.2.1] at h
  have e : P.indices.symm (fusionUnitClass k) = u := by simpa using h
  exact (P.indices.symm_apply_eq.mp e).symm

variable (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

/-- Push forward the based-ring identification along an equivalence. -/
def mapMarking : Categorification l.basedRingData k D :=
  (Realization.ofTable k l D _
    ((categoryTable_of_equivalence (k := k) E P.indices).trans (l.marking_table P))).identification

theorem map_indices (h : t.HasTrivialAutomorphisms) :
    P.indices.trans (SimpleClass.equivOfEquivalence E) = Q.indices :=
  h.numbering_unique ((categoryTable_of_equivalence (k := k) E P.indices).trans (l.marking_table P))
    (l.marking_table Q)

theorem map_simple (h : t.HasTrivialAutomorphisms) (i : Fin n) :
    Nonempty (E.functor.obj (P.indices i).rep ≅ (Q.indices i).rep) := by
  have e := l.map_indices P Q E h
  exact ⟨(SimpleClass.mapRepIso E.functor (P.indices i)).symm ≪≫
    eqToIso (congrArg (fun f : Fin n ≃ SimpleClass D => (f i).rep) e)⟩

theorem based_iff (h : t.HasTrivialAutomorphisms) :
    P.BasedEquivalent Q ↔ IsTensorEquivalent k C D := by
  rw [isTensorEquivalent_iff]
  constructor
  · rintro ⟨F,lin,⟨mon⟩,_⟩
    exact ⟨F,mon,Functor.additive_of_preserves_binary_products F.functor,lin⟩
  · rintro ⟨F,mon,add,lin⟩
    exact ⟨F,lin,⟨mon⟩,l.map_simple P Q F h⟩

end Laws
end CatLib.FusionTable
