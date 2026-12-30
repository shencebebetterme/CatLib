/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:53:58 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Conjugacy
public import CatLib.CategoryTheory.Monoidal.ConjugateIsomorphism
public import CatLib.Classification.RankFive.Izumi.Recovery
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-! # Equivalence of reflection equivariantizations

After a tensor equivalence to a Galois form, inversion on isomorphism
classes still takes every simple line to its dual. Conjugacy therefore
supplies the comparison on the generator. The universal grading of the
near-group row is trivial, so this comparison suffices for descent.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory CyclicTwo CategoricalGroupAction TensorCategory
open IzumiXu IzumiXu.Galois IzumiXu.Action
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable (σ : ℂ ≃+* ℂ) {D : Type*} [Category* D] [FusionCategory ℂ D]
    [CategoricalGroupAction Two D] [TensorGroupAction ℂ Two D]
    (E : Space .six σ ≌ D) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ]

omit [CategoricalGroupAction Two D] [TensorGroupAction ℂ Two D] in
private theorem numbering :
    categoryTable ℂ ((ordering.trans (Galois.labels .six σ)).trans
      (SimpleClass.equivOfEquivalence E)) = (row .six).table :=
  (categoryTable_of_equivalence (k := ℂ) E _).trans (Galois.catalog .six σ)

omit [TensorGroupAction ℂ Two D] in
private theorem lines (t : ∀ i : SimpleClass D,
    SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i) (a : Label) :
    Nonempty ((E.functor ⋙ act D flip ⋙ E.inverse).obj (Galois.line .six σ a) ≅
      Galois.line .six σ (IzumiXu.dual a)) := by
  let f := (ordering.trans (Galois.labels .six σ)).trans (SimpleClass.equivOfEquivalence E)
  let j (x : Fin 4) : (f x).rep ≅ E.functor.obj (Galois.line .six σ (ordering x)) := by
    let : Simple (Galois.line .six σ (ordering x)) := GradedVec.simple_line ℂ _
    exact SimpleClass.mapRepIso E.functor (Galois.labels .six σ (ordering x)) ≪≫
      E.functor.mapIso (SimpleClass.repOfIso (Galois.line .six σ (ordering x)))
  obtain ⟨x,rfl⟩ := ordering.surjective a
  have d := ((row .six).table_laws.simple_labels ℂ f (numbering σ E)).2 x
  have hc := (t (f x)).trans d.symm
  have q : ∀ x, IzumiXu.dual (ordering x) = ordering ((row .six).dual x) := by decide
  rw [q]
  exact ⟨E.inverse.mapIso ((act D flip).mapIso (j x).symm ≪≫
    (SimpleClass.mapRepIso (act D flip) (f x)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep hc) ≪≫ j ((row .six).dual x)) ≪≫
    (E.unitIso.app _).symm⟩

/-- An inversion action on a Galois form is equivariantly equivalent
to the canonical reflection, including the coherence of the square. -/
theorem equivariant_fixed (e : IsTensorEquivalent ℂ D (Space .six σ))
    (t : ∀ i : SimpleClass D, SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i) :
    IsEquivariantlyEquivalent ℂ Two D (Space .six σ) := by
  obtain ⟨F,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp e.symm
  let := F.inverseMonoidal
  have sq := MonoidallyIsomorphic.conjugate_square F _ (flip_square D)
  obtain ⟨H,h,u,w⟩ := conjugacy σ _ (lines σ F t) sq
  let f := (ordering.trans (Galois.labels .six σ)).trans (SimpleClass.equivOfEquivalence F)
  let : Fintype (SimpleClass D) := Fintype.ofEquiv (Fin 4) f
  let := near_group_support.universal_trivial (numbering σ F)
  let K := F.symm.trans H
  let : K.functor.Monoidal := inferInstanceAs (F.inverse ⋙ H.functor).Monoidal
  let : K.functor.Linear ℂ := inferInstanceAs ((F.inverse ⋙ H.functor).Linear ℂ)
  exact equivariantly_equivalent_of_flip K
    (MonoidallyIsomorphic.descend F (act D flip) H.functor (act (Space .six σ) flip) w)

end CatLib.RankFive.Izumi
