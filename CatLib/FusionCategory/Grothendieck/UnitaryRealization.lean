/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:25:08 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationResize
public import CatLib.FusionCategory.Grothendieck.RealizationRelabel
public import CatLib.FusionRing.Table.Restriction
public import CatLib.TensorCategory.Unitary.Basic

/-! # Fusion-table realizations with an intrinsic unitary structure

The dagger, the complete norm and the unitary constraints all live on
the category carrying the marked Grothendieck ring. The comparison with
another tensor model can therefore keep the marking.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u v

/-- A marked complex fusion category with a compatible C*-structure. -/
structure UnitaryRealization {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)
    extends Realization.{u,v} ℂ h where
  [cstar : CStarCategory C]
  [unitaryMonoidal : UnitaryMonoidalCategory C]

namespace UnitaryRealization
variable {n : ℕ} {t : FusionTable n} {a d} {h : t.Laws a d}

/-- The unitary structure extends the original marked fusion structure. -/
@[instance_reducible] instance (P : UnitaryRealization h) : UFC P.C :=
  { P.fusion with cstar := P.cstar, unitaryMonoidal := P.unitaryMonoidal }

/-- Changing the indexing set keeps the given dagger and tensor constraints. -/
def relabel {m : ℕ} {s : FusionTable m} {b c} (P : UnitaryRealization.{u,v} h)
    (g : s.Laws b c) (e : Relabels t s) : UnitaryRealization.{u,v} g :=
  @UnitaryRealization.mk _ _ _ _ g (P.toRealization.relabel g e) P.cstar P.unitaryMonoidal

/-- Specialize relabeling to a prescribed permutation of a numbered table. -/
def reindex {s : FusionTable n} {b c}
    (P : UnitaryRealization.{u,v} h) (g : s.Laws b c)
    (e : Equiv.Perm (Fin n)) (ht : s = t.restrict e.toEmbedding) :
    UnitaryRealization.{u,v} g :=
  P.relabel g (Relabels.symm ⟨e,fun i j k => by rw [ht]; rfl⟩)

variable {C : Type u} [Category.{v} C] [UFC C]

def ofTable (h : t.Laws a d) (e : Fin n ≃ SimpleClass C) (ht : categoryTable ℂ e = t) :
    UnitaryRealization.{u,v} h :=
  @UnitaryRealization.mk _ _ _ _ h (Realization.ofTable ℂ h C e ht)
    (inferInstanceAs (CStarCategory C)) (inferInstanceAs (UnitaryMonoidalCategory C))

/-- Transfer the numbering along a tensor equivalence from a unitary category. -/
def ofEquivalence (P : Realization ℂ h) (e : C ≌ P.C) [e.functor.Additive]
    [e.functor.Linear ℂ] [e.functor.Monoidal] : UnitaryRealization.{u,v} h :=
  @UnitaryRealization.mk _ _ _ _ h (P.ofEquivalence e)
    (inferInstanceAs (CStarCategory C)) (inferInstanceAs (UnitaryMonoidalCategory C))

theorem ofEquivalence_labels (P : Realization ℂ h) (e : C ≌ P.C) [e.functor.Additive]
    [e.functor.Linear ℂ] [e.functor.Monoidal] (i : Fin n) :
    SimpleClass.equivOfEquivalence e ((ofEquivalence P e).labels i) = P.labels i :=
  P.ofEquivalence_labels e i

/-- Version with an unbundled target, so typeclass inference can see
the concrete category and its tensor functor. -/
def ofTableEquivalence {D : Type*} [Category* D] [FusionCategory ℂ D]
    (h : t.Laws a d) (labels : Fin n ≃ SimpleClass D) (ht : categoryTable ℂ labels = t)
    (e : C ≌ D) [A : e.functor.Additive] [L : e.functor.Linear ℂ] [M : e.functor.Monoidal] :
    UnitaryRealization.{u,v} h :=
  @ofEquivalence _ _ _ _ h C _ _ (.ofTable ℂ h D labels ht) e A L M

theorem ofTableEquivalence_labels {D : Type*} [Category* D] [FusionCategory ℂ D]
    (h : t.Laws a d) (labels : Fin n ≃ SimpleClass D) (ht : categoryTable ℂ labels = t)
    (e : C ≌ D) [e.functor.Additive] [e.functor.Linear ℂ] [e.functor.Monoidal] (i : Fin n) :
    SimpleClass.equivOfEquivalence e ((ofTableEquivalence h labels ht e).labels i) = labels i :=
  (SimpleClass.equivOfEquivalence e).apply_symm_apply _

end UnitaryRealization
end CatLib.FusionTable
