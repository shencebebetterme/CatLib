/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:29:58 +08:00
-/
module

public import CatLib.FusionCategory.ResizeUniverses
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.TensorCategory.Semisimple.MarkingTransport

/-! # Transporting a marked categorification between universes -/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Realization
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u v w

variable {k : Type w} [Field k]
    {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d} (P : Realization k h)

/-- Transfer a marked table along a tensor equivalence. -/
def ofEquivalence {D : Type*} [Category* D] [FusionCategory k D] (e : D ≌ P.C)
    [e.functor.Monoidal] : Realization k h := by
  let : e.symm.functor.Monoidal := e.inverseMonoidal
  exact ⟨D, P.identification.transport e.symm⟩

theorem ofEquivalence_labels {D : Type*} [Category* D] [FusionCategory k D] (e : D ≌ P.C)
    [e.functor.Monoidal] (i : Fin n) :
    SimpleClass.equivOfEquivalence e ((P.ofEquivalence e).labels i) = P.labels i :=
  (SimpleClass.equivOfEquivalence e).apply_symm_apply _

theorem exists_resize :
    ∃ (Q : Realization.{max u w,max v w,w} k h) (e : Q.C ≌ P.C),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal ∧
      ∀ i, SimpleClass.equivOfEquivalence e (Q.labels i) = P.labels i := by
  obtain ⟨D,c,b,e,l,⟨m⟩⟩ := FusionCategory.exists_model_in_universes.{u,v} k P.C
  exact ⟨P.ofEquivalence e,e,l,⟨m⟩,P.ofEquivalence_labels e⟩

/-- Choose a realization with the same marking in two prescribed universes. -/
def resize : Realization.{max u w,max v w,w} k h :=
  (exists_resize.{u,v} P).choose

theorem resize_labels :
    ∃ e : (resize.{u,v} P).C ≌ P.C,
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal ∧
      ∀ i, SimpleClass.equivOfEquivalence e ((resize.{u,v} P).labels i) = P.labels i :=
  (exists_resize.{u,v} P).choose_spec

theorem resize_equivalent : TensorCategory.IsTensorEquivalent k (resize.{u,v} P).C P.C := by
  obtain ⟨e,l,⟨m⟩,_⟩ := resize_labels.{u,v} P
  exact (TensorCategory.isTensorEquivalent_iff k _ _).mpr
    ⟨e,m,Functor.additive_of_preserves_binary_products _,l⟩

end CatLib.FusionTable.Realization
