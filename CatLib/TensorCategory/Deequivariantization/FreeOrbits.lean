/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:28:12 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.BraidedRecovery
public import CatLib.TensorCategory.Equivariantization.InductionSimple
import CatLib.TensorCategory.Equivariantization.SimpleCarrier
import CatLib.FusionCategory.Grading.TambaraYamagamiImage
import CatLib.FusionCategory.Pointed.Rank

/-! # Detecting free orbits in a pointed de-equivariantization

If each simple outside the kernel has dimension equal to the group order,
induction of a nonunit line maps onto a simple of its own dimension. Thus it
is simple, and its stabilizer is trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)] [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    {J : C ⥤ D} [J.Braided] [J.Additive]
    (dom : IsDominant J) (pt : IsPointedTensorCategory (C := D))
    (dims : ∀ i : SimpleClass C, ¬ IsSumOfTensorUnits (J.obj i.rep) →
      fusionFPDim k i.rep = Nat.card G)

include dom pt dims

section Action
variable [CategoricalGroupAction G D] [TensorGroupAction k G D] [IsBraidedGroupAction G D]
    (E : LinearBraidedEquivalence k C (EquivariantObject G D))
    (q : E.equiv.functor ⋙ EquivariantObject.forget G D ≅ J)

include q in
theorem simple_induction_of_nonunit (X : D) [Simple X] (ne : ¬ Nonempty (X ≅ 𝟙_ D)) :
    Simple ((induction G D).obj X) := by
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  obtain ⟨i,f,hf⟩ := TensorConstituents.surjective_of_dominant k J dom (SimpleClass.of X)
  let e := SimpleClass.repOfIso X
  let a : X ⟶ J.obj i.rep := e.inv ≫ f
  have ha : a ≠ 0 := by
    intro h
    apply hf
    simpa [a] using congrArg (e.hom ≫ ·) h
  have d := dims i (fun h => ne (h.simple ha))
  let Y := E.equiv.functor.obj i.rep
  let : Simple Y := simple_obj E.equiv.functor _
  let b : X ⟶ Y.obj := a ≫ q.inv.app i.rep
  have hb : b ≠ 0 := by
    intro h
    apply ha
    simpa [b] using congrArg (· ≫ q.hom.app i.rep) h
  let := inductionDesc_epi_of_simple (Y := Y) hb
  have dx : fusionFPDim k X = 1 := by
    rw [← fusionFPDim_iso k e]
    exact fusionFPDim_rep_of_invertible k _ (pt _ inferInstance)
  let := isIso_of_epi_of_fusionFPDim k (inductionDesc (Y := Y) b) (by
    rw [fpDim_induction,dx,mul_one]
    change _ = fusionFPDim k (E.equiv.functor.obj i.rep)
    rw [fusionFPDim_map k E.equiv.functor (fun U V => (Functor.Monoidal.μIso _ U V).symm)
      (Functor.Monoidal.εIso _).symm,d,Nat.card_eq_fintype_card])
  exact Simple.of_iso (asIso (inductionDesc (Y := Y) b))
end Action

/-- The prescribed dimensions force the quotient action to be free off the unit. -/
theorem Recovered.free_orbits (r : Recovered k G J) :
    ∃ (_ : CategoricalGroupAction G D) (_ : TensorGroupAction k G D)
      (_ : IsBraidedGroupAction G D) (E : LinearBraidedEquivalence k C (EquivariantObject G D)),
      (∀ (X : D) [Simple X], ¬ Nonempty (X ≅ 𝟙_ D) → simpleStabilizer G X = ⊥) ∧
      ∃ q : E.equiv.functor ⋙ EquivariantObject.forget G D ≅ J, q.hom.IsMonoidal := by
  obtain ⟨a,t,b,e,l,m,q,p⟩ := r
  let E : LinearBraidedEquivalence k C (EquivariantObject G D) :=
    { equiv := e, braided := m, additive := Functor.additive_of_preserves_binary_products _, linear := l }
  refine ⟨a,t,b,E,?_,q,p⟩
  intro X s ne
  let := simple_induction_of_nonunit dom pt dims E q X ne
  rw [← Subgroup.card_eq_one,← end_finrank_induction k,finrank_endomorphism_simple_eq_one k]

end CatLib.Deequivariantization
