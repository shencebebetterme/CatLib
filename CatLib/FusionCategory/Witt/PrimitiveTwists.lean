/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:47:13 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PrimitiveRule
public import CatLib.Modular.ReverseRibbonData

/-! # Primitive-root classification by the twist over the given field

The representative for each primitive root is obtained by transport from
the corresponding complex model. Its measured simple twist is the actual
specified field element. Thus the classification and equality criteria
are independent of any embedding of scalar fields.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory FusionTable FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {m n : ℕ} {t : FusionTable n}

namespace PrimitiveRule
variable {F : PrimitiveFamily m} {i : Fin n} {d : ℕ} (a : PrimitiveRule F t i d)
variable (k)
include a

/-- A primitive family parameter labels the d-th power twist over the given field. -/
def labels : RootLabel m ≃ {z : k // IsPrimitiveRoot z m} :=
  (TorsionRoots.primitivePower ℂ (lt_trans (by decide : 1 < 2) F.gt) a.coprime).trans
    (TorsionRoots.primitiveEquiv (fieldRoots k).symm (lt_trans (by decide : 0 < 2) F.gt))

/-- The representative with the prescribed measured twist. -/
def model (z : {z : k // IsPrimitiveRoot z m}) : Model k :=
  (F.model ((a.labels k).symm z)).overField k

theorem classificationByTwist : ClassifiesRule t (a.model k) :=
  (a.classification.overField k).reindex (a.labels k)

theorem card_labels : Nat.card {z : k // IsPrimitiveRoot z m} = m.totient := by
  let : NeZero m := ⟨by have := F.gt; omega⟩
  exact (Nat.card_congr (a.labels k).symm).trans (Complex.natCard_isPrimitiveRoot _)

theorem card_braided :
    Nat.card (Quotient (modelEquivalence (fun X : Model k => RealizesRule t X))) = m.totient :=
  (a.classificationByTwist k).card_braided.trans (a.card_labels k)

theorem card_witt :
    Nat.card {x : WittGroup k // ∃ X : Model k, RealizesRule t X ∧ classOf X = x} = m.totient :=
  (a.classificationByTwist k).card_witt.trans (a.card_labels k)

section Measured
variable {X Y : Model k} (e : Fin n ≃ SimpleClass X.C) (h : categoryTable k e = t)
    (r : RibbonStructure X.C)
include h

/-- The primitive scalar is recovered from the original category with
any numbering of its rule and any ribbon structure. -/
theorem measure_over :
    ∃ z, classOf X = classOf (a.model k z) ∧ twistScalar k r (e i) = z.val := by
  let P := X.complexComparison
  obtain ⟨z,b,v⟩ := a.measure X.complexRepresentative
    (e.trans P.labels) ((P.fusion.table e).symm.trans h) (P.ribbons r)
  refine ⟨a.labels k z,(fieldComparison k).injective ?_,?_⟩
  · rw [model,Model.overField_class,Equiv.symm_apply_apply,← X.complexRepresentative_class,b]
  let q := TorsionRoots.ofPrimitive (lt_trans (by decide : 0 < 2) F.gt)
    (TorsionRoots.primitivePower ℂ (lt_trans (by decide : 1 < 2) F.gt) a.coprime z)
  have u : fieldRoots k (twistRoot k r (e i)) = q := (P.twist _ _).trans (Subtype.ext v)
  exact congrArg (fun x : CommMonoid.torsion k => x.val) ((fieldRoots k).eq_symm_apply.mpr u)

theorem twist_index :
    ((a.classificationByTwist k).index
      ⟨X,relabels_iff_exists_categoryTable.mpr ⟨e,h⟩⟩).val = twistScalar k r (e i) := by
  obtain ⟨z,p,w⟩ := a.measure_over k e h r
  let A := a.classificationByTwist k
  exact (congrArg Subtype.val (A.distinct ((A.index_spec _).symm.trans p))).trans w.symm

variable (f : Fin n ≃ SimpleClass Y.C) (g : categoryTable k f = t) (s : RibbonStructure Y.C)
include g

theorem class_eq_iff :
    classOf X = classOf Y ↔ twistScalar k r (e i) = twistScalar k s (f i) := by
  obtain ⟨z,p,w⟩ := a.measure_over k e h r
  obtain ⟨z',p',w'⟩ := a.measure_over k f g s
  rw [p,p',w,w']
  exact (a.classificationByTwist k).distinct.eq_iff.trans Subtype.ext_iff

theorem class_neg_iff :
    classOf X = -classOf Y ↔ twistScalar k r (e i) = (twistScalar k s (f i))⁻¹ := by
  rw [← reverse_class,a.class_eq_iff k (Y:=Y.reverse) e h r f g s.reverse]
  exact iff_of_eq (congrArg (_ = ·) (reverseRibbon_twist_over k s (f i)))

end Measured

theorem model_twist (z : {z : k // IsPrimitiveRoot z m})
    (e : Fin n ≃ SimpleClass (a.model k z).C) (h : categoryTable k e = t)
    (r : RibbonStructure (a.model k z).C) : twistScalar k r (e i) = z.val := by
  obtain ⟨z',p,w⟩ := a.measure_over k (X:=a.model k z) e h r
  exact w.trans (congrArg Subtype.val ((a.classificationByTwist k).distinct p).symm)

end PrimitiveRule
end CatLib.Witt
