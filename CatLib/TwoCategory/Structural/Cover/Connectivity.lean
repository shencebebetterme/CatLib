/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:29:02 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Finite

/-! # A connectedness criterion for free objects

The argument behind Décoppet, *Drinfeld Centers and Morita Equivalence
Classes of Fusion 2-Categories*, Lemma 4.2.1. Use the hom equivalences
of the free and forgetful adjunction. The crucial hypothesis concerns
simplicity of the adjunction unit on simples, which in the two-sided
case is the insertion of two copies of the algebra unit. The criterion
works with any simple base object in the target.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false

variable {B D : Type*} [Bicategory B] [Bicategory D]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : D, Abelian (X ⟶ Y)]

/-- A nonzero arrow from a sum is nonzero on at least one summand. -/
theorem DirectSum.some_linked {ι : Type*} {V : ι → B} {P Y : B} (s : DirectSum V P)
    (h : Linked P Y) : ∃ i, Linked (V i) Y := by
  obtain ⟨f,hf⟩ := h
  by_contra! e
  apply hf
  rw [IsZero.iff_id_eq_zero]
  apply s.toCoproductCocone.hom_ext
  intro i
  have hz : IsZero (s.ι₀ i ≫ f) := by
    by_contra ne
    exact e i ⟨_,ne⟩
  exact hz.eq_of_src _ _

/-- Support at every simple is equivalent to generation by sums and
2-condensations. In fact, each simple is already a direct condensate. -/
theorem generates_iff_linked (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B]
    (sums : HasFiniteSums B) (dec : HasSimpleDecompositions B) (G : B) :
    Generates G ↔ ∀ X : B, SimpleObject X → Linked X G := by
  constructor
  · intro h X sx
    obtain ⟨_,_,⟨p⟩,⟨c⟩⟩ := h X
    obtain ⟨_,l⟩ := p.some_linked c.linked
    exact l.symm
  · intro h
    exact generates_of_simples sums dec (fun X sx => (h X sx).symm.condenses k)

namespace Structural

variable (F : B → D) (U : Pseudofunctor D B)
    (adj : ∀ X Y, (F X ⟶ Y) ≌ (X ⟶ U.obj Y))

include adj in
theorem linked_iff (X : B) (Y : D) :
    Linked (F X) Y ↔ Linked X (U.obj Y) := by
  let e := adj X Y
  constructor
  · rintro ⟨f,h⟩
    exact ⟨e.functor.obj f, fun z => h ((e.inverse.map_isZero z).of_iso (e.unitIso.app f))⟩
  · rintro ⟨f,h⟩
    exact ⟨e.inverse.obj f, fun z => h ((e.functor.map_isZero z).of_iso (e.counitIso.app f).symm)⟩

variable (unit : ∀ X, SimpleObject X → Simple ((adj X (F X)).functor.obj (𝟙 (F X))))

include unit in
theorem free_simple (X : B) (h : SimpleObject X) : SimpleObject (F X) :=
  (simple_obj_iff (adj X (F X)).functor _).mp (unit X h)

omit [∀ X Y : B, Abelian (X ⟶ Y)] in
theorem forget_nonzero [∀ Y : D, (U.mapFunctor Y Y).Faithful]
    (Y : D) [SimpleObject Y] : ¬ IsZero (𝟙 (U.obj Y)) := by
  intro h
  apply Simple.not_isZero (𝟙 Y)
  rw [IsZero.iff_id_eq_zero]
  apply (U.mapFunctor Y Y).map_injective
  exact (h.of_iso (U.mapId Y)).eq_of_src _ _

variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [∀ X Y : D, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [HasAdjoints B]
    [LocallyFiniteSemisimple k D] [HasAdjoints D]

include unit k in
/-- In the bimodule application take the regular bimodule for `A`.
Only the source needs finite sums and simple decompositions. No global splitting axiom is needed. -/
theorem connected_iff (sums : HasFiniteSums B) (dec : HasSimpleDecompositions B)
    [∀ Y : D, (U.mapFunctor Y Y).Faithful] (A : D) [SimpleObject A] :
    Connected D ↔ Generates (U.obj A) := by
  rw [generates_iff_linked k sums dec]
  constructor
  · intro h X sx
    exact (linked_iff F U adj X A).mp (h _ _ (free_simple F U adj unit X sx) inferInstance)
  · intro h
    have link (Y : D) (sy : SimpleObject Y) : Linked A Y := by
      obtain ⟨_,V,hv,⟨q⟩⟩ := dec (U.obj Y)
      obtain ⟨i,hi⟩ := q.some_linked (Y := U.obj Y) ⟨_,forget_nonzero U Y⟩
      let : SimpleObject (F (V i)) := free_simple F U adj unit _ (hv i)
      exact Linked.trans k ((linked_iff F U adj _ A).mpr (h _ (hv i))).symm
        ((linked_iff F U adj _ Y).mpr hi)
    exact fun X Y sx sy => Linked.trans k (link X sx).symm (link Y sy)

end Structural
end CatLib.TwoCategory
