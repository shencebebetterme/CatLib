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
namespace CatLib
open CategoryTheory TensorCategory

/-- Forget the prescribed action of a tensor equivalence on simple labels. -/
theorem Categorification.BasedEquivalent.tensor {I R : Type*} [Ring R] {B : BasedRingData I R}
    {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]
    {P : Categorification B k C} {Q : Categorification B k D}
    (e : P.BasedEquivalent Q) : IsTensorEquivalent k C D := by
  obtain ⟨E,l,⟨mon⟩,_⟩ := e
  exact (isTensorEquivalent_iff k C D).mpr
    ⟨E,mon,Functor.additive_of_preserves_binary_products E.functor,l⟩

end CatLib

namespace CatLib.FusionTable
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n : ℕ} {t : FusionTable n} {u d} {k : Type*} [Field k]
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]

/-- Simultaneous permutations of all three indices preserving the
multiplication coefficients. The group law is function composition. -/
def automorphisms (t : FusionTable n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {p | ∀ i j a, t (p i) (p j) (p a) = t i j a}
  one_mem' := fun _ _ _ => rfl
  mul_mem' {p q} hp hq i j a := (hp (q i) (q j) (q a)).trans (hq i j a)
  inv_mem' {p} hp i j a := by
    simpa using (hp (p.symm i) (p.symm j) (p.symm a)).symm

/-- Two numberings of one category by the same table differ by a
permutation preserving its coefficients. -/
theorem change_labels_mem {e f : Fin n ≃ SimpleClass C}
    (he : categoryTable k e = t) (hf : categoryTable k f = t) :
    e.trans f.symm ∈ t.automorphisms := by
  intro i j a
  conv_lhs => rw [← hf]
  rw [← he]
  simp [categoryTable]

/-- Every simultaneous permutation preserving all structure constants
fixes each label. -/
def HasTrivialAutomorphisms (t : FusionTable n) : Prop :=
  ∀ p : Equiv.Perm (Fin n), (∀ i j a, t (p i) (p j) (p a) = t i j a) → ∀ i, p i = i

instance (t : FusionTable n) : Decidable t.HasTrivialAutomorphisms := by
  letI : Fintype (Equiv.Perm (Fin n)) := fintypePerm
  unfold HasTrivialAutomorphisms
  infer_instance

theorem hasTrivialAutomorphisms_iff :
    t.HasTrivialAutomorphisms ↔ Subsingleton t.automorphisms := by
  constructor
  · intro h
    have one (p : t.automorphisms) : p = 1 :=
      Subtype.ext (Equiv.ext (h p.val p.property))
    exact ⟨fun p q => (one p).trans (one q).symm⟩
  · intro h p hp i
    exact congrArg (fun x : t.automorphisms => x.val i) (h.elim ⟨p,hp⟩ 1)

theorem HasTrivialAutomorphisms.numbering_unique (h : t.HasTrivialAutomorphisms)
    {e f : Fin n ≃ SimpleClass C} (he : categoryTable k e = t) (hf : categoryTable k f = t) :
    e = f := by
  ext i
  exact f.symm_apply_eq.mp (h _ (change_labels_mem he hf) i)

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
  refine ⟨fun e => e.tensor,fun e => ?_⟩
  obtain ⟨F,mon,add,lin⟩ := (isTensorEquivalent_iff _ _ _).mp e
  exact ⟨F,lin,⟨mon⟩,l.map_simple P Q F h⟩

end Laws
end CatLib.FusionTable
