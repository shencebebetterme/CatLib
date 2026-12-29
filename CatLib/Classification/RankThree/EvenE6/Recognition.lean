/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:22:12 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Galois
public import CatLib.Models.EvenE6.Category
public import CatLib.Models.RankThree.Tables
public import CatLib.FusionCategory.GoodReduction.VacuumNorm
public import CatLib.FusionCategory.Deformation.AssociatorReconstruction
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Resize
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Numbered recognition of the even E₆ categories

Ostrik's numbering lists the noninvertible object before the sign
object. The diagonal fusion coefficients are all different, so every
linear tensor equivalence respects these numbers automatically.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6
open CategoryTheory RankThree FusionMultiplicity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- The three multiplicities of a label in its own square distinguish
the three simples. -/
theorem preserves_labels {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D]
    (e : Fin 3 ≃ SimpleClass C) (f : Fin 3 ≃ SimpleClass D)
    (he : categoryTable ℂ e = table .evenE6) (hf : categoryTable ℂ f = table .evenE6)
    (E : C ≌ D) [E.functor.Monoidal] [E.functor.Linear ℂ] (i : Fin 3) :
    SimpleClass.equivOfEquivalence E (e i) = f i := by
  let := E.functor.additive_of_preserves_binary_products
  obtain ⟨j,r⟩ := f.surjective (SimpleClass.equivOfEquivalence E (e i))
  have d : table .evenE6 j j j = table .evenE6 i i i := calc
    _ = categoryTable ℂ f j j j := by rw [hf]
    _ = categoryTable ℂ (e.trans (SimpleClass.equivOfEquivalence E)) i i i := by
      simp only [categoryTable,Equiv.trans_apply,r]
    _ = _ := by rw [categoryTable_of_equivalence,he]
  have v : j = i := (by decide : ∀ a b : Fin 3,
    table .evenE6 a a a = table .evenE6 b b b → a = b) j i d
  exact r.symm.trans (congrArg f v)

namespace Parameter

variable (a : Parameter)

def numbering : Fin 3 ≃ SimpleClass a.Space := a.model.data.numbering (Equiv.swap 1 2)

theorem table_eq : categoryTable ℂ a.numbering = table .evenE6 :=
  (form.fiber_table a.automorphism.toRingEquiv.toRingHom (RingHom.id ℂ)
    (Equiv.swap 1 2)).trans categoryTable_eq

theorem line_labels (i : Label) :
    a.numbering (Equiv.swap 1 2 i) = @SimpleClass.of a.Space _ _ (a.model.line i)
      (GradedVec.simple_line ℂ i) := by
  unfold numbering Rules.Recoupling.numbering
  rw [Equiv.trans_apply,Equiv.swap_apply_self]
  rfl

theorem lines (c : Parameter) (E : a.Space ≌ c.Space)
    [E.functor.Monoidal] [E.functor.Linear ℂ] (i : Label) :
    Nonempty (E.functor.obj (a.model.line i) ≅ c.model.line i) := by
  let : Simple (a.model.line i) := GradedVec.simple_line ℂ i
  let : Simple (c.model.line i) := GradedVec.simple_line ℂ i
  have t := preserves_labels _ _ a.table_eq c.table_eq E (Equiv.swap 1 2 i)
  rw [a.line_labels,c.line_labels] at t
  exact ⟨(E.functor.mapIso (SimpleClass.repOfIso _)).symm ≪≫
    (SimpleClass.mapRepIso E.functor _).symm ≪≫ eqToIso (congrArg SimpleClass.rep t) ≪≫
    SimpleClass.repOfIso _⟩

end Parameter

section
variable {C : Type*} [CategoryTheory.Category.{0} C] [FusionCategory ℂ C]
    (e : Fin 3 ≃ SimpleClass C) (h : categoryTable ℂ e = table .evenE6)
include h

private theorem multiplicities (a b c : Label) :
    fusionMultiplicity ℂ (e (Equiv.swap 1 2 a)).rep (e (Equiv.swap 1 2 b)).rep
      (e (Equiv.swap 1 2 c)).rep = Fintype.card {i // rules.allows a b c i} := by
  change categoryTable ℂ e _ _ _ = _
  rw [h]
  change selfDualTable 1 0 2 0 _ _ _ = _
  rw [← categoryTable_eq,numbering,Rules.Recoupling.categoryTable_numbering,
    Equiv.swap_apply_self,Equiv.swap_apply_self,Equiv.swap_apply_self]

private theorem classified_standard :
    ∃ a : Parameter, TensorCategory.IsTensorEquivalent ℂ a.Space C := by
  obtain ⟨R,E,l,⟨m⟩,_⟩ := rules.exists_recoupling_of_multiplicities ℂ
    ((Equiv.swap 1 2).trans e) (split_of_isAlgClosed C ℂ) (multiplicities e h)
  let : RigidCategory R.Space := rigidCategoryOfEquivalence E.toAdjunction
  obtain ⟨u,a,t⟩ := orbit R
  have q : ∃ F : (u • R).Space ≌ C, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal := by
    let J := Rules.VertexGauge.equivalence u R
    let := J.inverseMonoidal
    exact ⟨J.symm.trans E,l,⟨inferInstance⟩⟩
  rw [t] at q
  obtain ⟨F,fl,⟨fm⟩⟩ := q
  exact ⟨a,(TensorCategory.isTensorEquivalent_iff ..).mpr
    ⟨F,fm,F.functor.additive_of_preserves_binary_products,fl⟩⟩

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 3 ≃ SimpleClass C) (h : categoryTable ℂ e = table .evenE6)
include h

theorem classified : ∃ a : Parameter, TensorCategory.IsTensorEquivalent ℂ a.Space C := by
  obtain ⟨D,cat,fus,E,l,⟨m⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let := E.functor.additive_of_preserves_binary_products
  obtain ⟨a,ha⟩ := classified_standard _ ((categoryTable_of_equivalence E e).trans h)
  have g : TensorCategory.IsTensorEquivalent ℂ C D :=
    (TensorCategory.isTensorEquivalent_iff ..).mpr ⟨E,m,inferInstance,l⟩
  exact ⟨a,ha.trans g.symm⟩

/-- Every categorification, with any prescribed even E₆ numbering,
admits a linear tensor equivalence from a Galois model. -/
theorem recognize :
    ∃ (a : Parameter) (E : a.Space ≌ C), E.functor.Linear ℂ ∧
      Nonempty E.functor.Monoidal ∧ ∀ i, SimpleClass.equivOfEquivalence E (a.numbering i) = e i := by
  obtain ⟨a,ha⟩ := classified e h
  obtain ⟨E,m,_,l⟩ := (TensorCategory.isTensorEquivalent_iff ..).mp ha
  exact ⟨a,E,l,⟨m⟩,preserves_labels _ _ a.table_eq h E⟩

end CatLib.EvenE6
