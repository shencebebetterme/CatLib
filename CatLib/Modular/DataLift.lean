/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:53:07 +08:00
-/
module

public import CatLib.Modular.DataEquiv
public import CatLib.TensorCategory.BraidedComposition
public import CatLib.Modular.TwistComparison
public import CatLib.FusionCategory.Braid.RibbonComparison
public import CatLib.TensorCategory.Ribbon.EquivalenceTransport
public import CatLib.FusionCategory.BraidedResize
public import CatLib.FusionCategory.Finiteness.BraidedClasses

/-! # Lifting a marked modular-data equivalence

Fix the actual bijection of labels throughout. To lift it, finding a
braided equivalence with this action suffices. Twist preservation then
follows on simples, hence on the whole semisimple category.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDataEquiv

open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D A : Type*} [Category* C] [Category* D] [Category* A]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D] [BraidedFusionCategory k A]
    {r : RibbonStructure C} {s : RibbonStructure D} {t : RibbonStructure A}
    (e : ModularDataEquiv k r s)

/-- A lift induces exactly the prescribed permutation of simples. -/
def Lifts : Prop :=
  ∃ E : LinearBraidedEquivalence k C D,
    TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ ∧
      SimpleClass.equivOfEquivalence E.equiv = e.labels

omit [IsAlgClosed k] in
theorem Lifts.equivalent {e : ModularDataEquiv k r s} (h : e.Lifts) :
    RibbonStructure.EquivalentOver k r s := by
  obtain ⟨E,w,_⟩ := h
  exact ⟨E,w⟩

theorem preservesTwist_of_labels (E : LinearBraidedEquivalence k C D)
    (a : SimpleClass.equivOfEquivalence E.equiv = e.labels) :
    TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ := by
  apply (E.preservesTwist_iff_scalars r s).mpr
  rw [a]
  exact e.twist

theorem lifts_of_braided (E : LinearBraidedEquivalence k C D)
    (a : SimpleClass.equivOfEquivalence E.equiv = e.labels) : e.Lifts :=
  ⟨E,e.preservesTwist_of_labels E a,a⟩

/-- Braided equivalence classes inducing the prescribed labels.
Every representative of every such class respects the given twists. -/
abbrev LiftClass := LinearBraidedEquivalence.LabelFiber k e.labels

theorem nonempty_liftClass : Nonempty e.LiftClass ↔ e.Lifts := by
  constructor
  · rintro ⟨x,a⟩
    revert a
    exact Quotient.inductionOn x fun F => e.lifts_of_braided F
  · rintro ⟨F,_,a⟩
    exact ⟨⟦F⟧,a⟩

theorem lifts_of_iso (E : LinearBraidedEquivalence k C D)
    (a : ∀ i, Nonempty (E.equiv.functor.obj i.rep ≅ (e.labels i).rep)) : e.Lifts := by
  apply e.lifts_of_braided E
  exact Equiv.ext fun i => SimpleClass.eq_of_iso
    (SimpleClass.mapRepIso E.equiv.functor i ≪≫ (a i).some)

theorem Lifts.symm {e : ModularDataEquiv k r s} (h : e.Lifts) : e.symm.Lifts := by
  obtain ⟨E,_,a⟩ := h
  exact e.symm.lifts_of_braided E.symm
    (show (SimpleClass.equivOfEquivalence E.equiv).symm = e.labels.symm by rw [a])

theorem Lifts.trans {e : ModularDataEquiv k r s} {f : ModularDataEquiv k s t}
    (h : e.Lifts) (g : f.Lifts) : (e.trans f).Lifts := by
  obtain ⟨E,_,a⟩ := h
  obtain ⟨F,_,b⟩ := g
  apply (e.trans f).lifts_of_iso (E.trans F)
  intro i
  change Nonempty (F.equiv.functor.obj (E.equiv.functor.obj i.rep) ≅ (f.labels (e.labels i)).rep)
  rw [← a,← b]
  exact ⟨F.equiv.functor.mapIso (SimpleClass.mapRepIso E.equiv.functor i).symm ≪≫
    (SimpleClass.mapRepIso F.equiv.functor _).symm⟩

/-- The distinguished label equivalence induced by transport of ribbons. -/
def transport (E : LinearBraidedEquivalence k C D) (r : RibbonStructure C) :
    ModularDataEquiv k r (RibbonStructure.equivOfBraided E.equiv r) :=
  ofPreservesTwist k _ _ E (RibbonStructure.map_equivOfBraided E.equiv r)

theorem transport_lifts (E : LinearBraidedEquivalence k C D) (r : RibbonStructure C) :
    (transport E r).Lifts :=
  ⟨E,RibbonStructure.map_equivOfBraided E.equiv r,rfl⟩


/-- Transport a lifting problem along a pair of known ribbon equivalences.
The action on the original labels is recovered after the round trip. -/
theorem lifts_of_transport {B : Type*} [Category* B] [BraidedFusionCategory k B]
    {u : RibbonStructure B} {p : ModularDataEquiv k r t} {q : ModularDataEquiv k s u}
    (hp : p.Lifts) (hq : q.Lifts) (h : ((p.symm.trans e).trans q).Lifts) : e.Lifts := by
  obtain ⟨E,w,a⟩ := (hp.trans h).trans hq.symm
  refine ⟨E,w,a.trans ?_⟩
  ext i
  change q.labels.symm (q.labels (e.labels (p.labels.symm (p.labels i)))) = _
  rw [q.labels.symm_apply_apply,p.labels.symm_apply_apply]

variable [CharZero k]

/-- A marked bijection identifies fusion tables with the indicated
numbering of the target, with no ambiguity from table automorphisms. -/
theorem table (hm : r.IsModular k) {n : ℕ} (p : Fin n ≃ SimpleClass C) :
    categoryTable k (p.trans e.labels) = categoryTable k p :=
  funext fun i => funext fun j => funext fun l =>
    ((e.rules hm).multiplicity (p i) (p j) (p l)).symm

end CatLib.ModularDataEquiv
