/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:47:20 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedLabels
public import CatLib.FusionCategory.Witt.FieldRepresentatives
import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.FusionCategory.Pointed.Braided.Transport
import CatLib.Classification.Modular.Pointed.Classes
import CatLib.TensorCategory.SimpleFamily
import CatLib.CategoryTheory.Semisimple.EssentialImage

/-! # The semion orientation from a simple self-crossing

The self-crossing can be measured in any ambient braided fusion category
containing the rank-two factor. In particular no ribbon on that factor
has to be chosen.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed
open CategoryTheory MonoidalCategory TensorCategory Witt
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- Self-crossings of simple objects in the image of a labelled pointed
category have the values of the corresponding metric form. -/
theorem Label.self_of_embedding (a : Label) {C : Type*} [Category* C]
    [BraidedFusionCategory ℂ C] (F : a.Model ⥤ C) [F.Braided] [F.Additive] [F.Linear ℂ]
    [F.Faithful] (U : C) [Simple U] (h : F.essImage U) :
    ∃ g : a.1.G, (β_ U U).hom = (a.form.q g : ℂ) • 𝟙 _ := by
  obtain ⟨V,⟨e⟩⟩ := h
  let := Simple.of_iso e
  obtain ⟨g,⟨u⟩,_⟩ := a.groupOfSimples.2.1 V (simple_of_faithful_obj F V)
  exact ⟨g,braiding_self_eq_smul_of_iso (F.mapIso u.symm ≪≫ e)
    (map_braiding_self_eq_smul F (a.self g))⟩

namespace Two

abbrev label (i : Fin 2) : Label := ⟨.cyclicTwo,i⟩
abbrev value (i : Fin 2) : WittGroup ℂ := classOf (label i).wittModel

theorem exists_label (a : Label) (r : a.rank = 2) : ∃ i, a = label i := by
  revert a
  decide +kernel

def coordinate (i : Fin 2) : ℂ := if i = 0 then Complex.I else -Complex.I

theorem coordinate_eq (i : Fin 2) :
    ((label i).form.q (Cyclic.gen 2) : ℂ) = coordinate i := by
  have h : (root (1 : ZMod 4) : ℂ) = Complex.I := by
    refine (show (root (1 : ZMod 4) : ℂ) = _ from root_natCast 4 1).trans ?_
    refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
    congr 1
    push_cast
    ring
  fin_cases i
  · exact h
  change (root (3 : ZMod 4) : ℂ) = -Complex.I
  rw [show (3 : ZMod 4) = (3:ℕ) • 1 by decide,root_nsmul,Units.val_pow_eq_pow_val,
    h,pow_succ,Complex.I_sq,neg_one_mul]

theorem detect (i j : Fin 2) (g : Cyclic 2) (e : ((label i).form.q g : ℂ) = coordinate j) :
    i = j := by
  obtain rfl|rfl := (by decide : ∀ x : Cyclic 2, x = 1 ∨ x = Cyclic.gen 2) g
  · have h : ((label i).form.q 1 : ℂ) = 1 := by
      fin_cases i <;> change (root (0 : ZMod 4) : ℂ) = 1 <;> simp
    rw [h] at e
    fin_cases j <;> have := congrArg Complex.re e <;> simp [coordinate] at this
  rw [coordinate_eq] at e
  fin_cases i <;> fin_cases j <;> first | rfl | (have := congrArg Complex.im e; norm_num [coordinate] at this)

theorem value_eq (i : Fin 2) :
    value i = if i = 0 then (WZW.Generation.primeLine ⟨2,Nat.prime_two⟩).val
      else -(WZW.Generation.primeLine ⟨2,Nat.prime_two⟩).val := by
  fin_cases i
  · exact congrArg Subtype.val Label.semion
  exact congrArg Subtype.val Label.reverse_semion

theorem value_neg (i : Fin 2) : value (1-i) = -value i := by
  fin_cases i <;> simp [value_eq]

theorem value_injective : Function.Injective value := by
  intro i j e
  have h : label i = label j :=
    (Label.prime_eq_iff (a:=label i) (b:=label j) Nat.prime_two Nat.prime_two).mp (Subtype.ext e)
  exact (Sigma.mk.inj h).2.eq

theorem value_order (i : Fin 2) : addOrderOf (value i) = 8 := by
  rw [value_eq]
  split <;> simp only [addOrderOf_neg,Witt.semion_order]

theorem value_pointed (i : Fin 2) : value i ∈ pointedSubgroup ℂ :=
  Signature.Pointed.presents_iff.mpr ⟨_,(label i).witt_presents⟩

/-- Any nondegenerate model of Perron dimension two is one of the two
semion categories. -/
theorem exists_equivalence {X : Model ℂ} (d : fusionGlobalFPDim (C:=X.C) ℂ = 2) :
    ∃ i, Nonempty (LinearBraidedEquivalence ℂ (label i).Model X.C) := by
  let := SimpleClass.fintype ℂ X.C
  have pt := FusionGrading.pointed_of_prime_globalFPDim (C:=X.C) Nat.prime_two (by simpa using d)
  have r : Nat.card (SimpleClass X.C) = 2 :=
    Nat.cast_injective (R:=ℝ) ((X.pointed_iff_nat_card.mp pt).symm.trans (by simpa using d))
  let := PointedFusionCategory.ofExisting ℂ X.C pt
  obtain ⟨a,E,_⟩ := braided_classification X.nd r.ge (by omega)
  obtain ⟨i,rfl⟩ := exists_label a ((Label.rank_of_equivalent E).trans r)
  exact ⟨i,E⟩

/-- Read the Witt class of the semion factor off a self-crossing in the ambient category. -/
theorem value_of_embedding {X : Model ℂ} (d : fusionGlobalFPDim (C:=X.C) ℂ = 2)
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (F : X.C ⥤ C) [F.Braided] [F.Additive] [F.Linear ℂ] (ff : F.FullyFaithful)
    (U : C) [Simple U] [Simple (U ⊗ U)] (h : F.essImage U)
    (i : Fin 2) (t : (β_ U U).hom = coordinate i • 𝟙 _) : classOf X = value i := by
  obtain ⟨j,⟨E⟩⟩ := exists_equivalence (X:=X) d
  obtain ⟨V,⟨e⟩⟩ := h
  let := ff.faithful
  obtain ⟨g,s⟩ := (label j).self_of_embedding (E.equiv.functor ⋙ F) U
    ⟨E.equiv.inverse.obj V,⟨F.mapIso (E.equiv.counitIso.app V) ≪≫ e⟩⟩
  rw [← detect j i g (smul_left_injective ℂ (id_nonzero (U ⊗ U)) (s.symm.trans t))]
  exact (of_equivalence (X:=(label j).wittModel) (Y:=X) E).symm

end Two
end CatLib.LowRankPointed
