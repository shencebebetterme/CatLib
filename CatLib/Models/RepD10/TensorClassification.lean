/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:24:58 +08:00
-/
module

public import CatLib.Models.RepD10.Marking
public import CatLib.Models.RepD10.Obstruction
public import CatLib.FusionCategory.FSymbol.Braided
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Tensor equivalence of dihedral categories

Exchanging the two doublets inverts the associator parameter. This
exhausts the freedom to relabel a tensor equivalence. The obstruction
from the reverse hexagon then excludes every nontrivial parameter
from the image of the braided forgetful map.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD10
open CategoryTheory MonoidalCategory FSymbol Symbols TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace Marking
variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

/-- The second possible numbering of the same category. -/
def exchanged (Q : Marking C) : Marking C :=
  (FusionTable.Realization.ofTable ℂ RankFour.Model.repD10.table_laws C
    (swap.trans Q.indices) (by
      funext a b c
      change categoryTable ℂ Q.indices (swap a) (swap b) (swap c) = _
      simp only [Q.table,RepD10.table,swap_iff])).identification

@[simp] theorem parameter_exchanged (Q : Marking C) :
    (Q.exchanged.parameter : ℂ) = (Q.parameter : ℂ)⁻¹ := by
  let h := fun a b c => (swap_iff a b c).symm
  let P := Q.presentation.basis.reindex swap h
  rw [Q.exchanged.parameter_of_basis P (fun a => ⟨eqToIso (Q.objects (swap a))⟩)]
  change phase (fun a b c t x y =>
    Q.presentation.basis.fSymbol (swap a) (swap b) (swap c) (swap t) (swap x) (swap y)) = _
  rw [Q.presentation.assoc]
  exact phase_swap _

/-- Every tensor equivalence either preserves both doublets or exchanges them. -/
theorem tensor_iff_based (Q : Marking C) (R : Marking D) :
    IsTensorEquivalent ℂ C D ↔ Q.BasedEquivalent R ∨ Q.BasedEquivalent R.exchanged := by
  constructor
  · intro h
    obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff _ _ _).mp h
    let j := Q.indices.trans (SimpleClass.equivOfEquivalence E)
    let f := j.trans R.indices.symm
    have e (i) : R.indices (f i) = j i := R.indices.apply_symm_apply _
    have tablej : categoryTable ℂ j = RankFour.Model.repD10.table :=
      (categoryTable_of_equivalence (k := ℂ) E Q.indices).trans Q.table
    have rel (i j' k) : N (f i) (f j') (f k) ↔ N i j' k := by
      have eq : RankFour.Model.repD10.table (f i) (f j') (f k) =
          RankFour.Model.repD10.table i j' k := by
        conv_lhs => rw [← R.table]
        conv_rhs => rw [← tablej]
        simp only [categoryTable,e]
      rw [RepD10.table,RepD10.table] at eq
      simpa using (congrArg (fun n : ℕ => n = 1) eq).to_iff
    have obj (i) : Nonempty (E.functor.obj (Q.indices i).rep ≅ (R.indices (f i)).rep) :=
      ⟨(SimpleClass.mapRepIso E.functor (Q.indices i)).symm ≪≫
        eqToIso (congrArg SimpleClass.rep (e i).symm)⟩
    rcases (relabel_iff f).mp rel with t|t
    · rw [t] at obj
      exact .inl ⟨E,l,⟨m⟩,obj⟩
    · rw [t] at obj
      exact .inr ⟨E,l,⟨m⟩,obj⟩
  · rintro (⟨E,l,⟨m⟩,_⟩ | ⟨E,l,⟨m⟩,_⟩) <;>
      exact (isTensorEquivalent_iff _ _ _).mpr
        ⟨E,m,Functor.additive_of_preserves_binary_products E.functor,l⟩

theorem tensor_iff_parameter (Q : Marking C) (R : Marking D) :
    IsTensorEquivalent ℂ C D ↔ (Q.parameter : ℂ) = R.parameter ∨
      (Q.parameter : ℂ) = (R.parameter : ℂ)⁻¹ := by
  rw [Q.tensor_iff_based R,Q.based_iff_parameter R,Q.based_iff_parameter R.exchanged,
    Subtype.ext_iff,Subtype.ext_iff,R.parameter_exchanged]

theorem tensor_iff (Q : Marking C) (z : Root) :
    IsTensorEquivalent ℂ C (TensorModel z) ↔ (Q.parameter : ℂ) = z ∨
      (Q.parameter : ℂ) = (z : ℂ)⁻¹ := by
  rw [Q.tensor_iff_parameter (tensorMarking z),parameter_tensorMarking]

theorem tensor (Q : Marking C) : IsTensorEquivalent ℂ C (TensorModel Q.parameter) :=
  (Q.tensor_iff _).mpr (.inl rfl)

theorem untwisted (Q : Marking C) [BraidedCategory C] : (Q.parameter : ℂ) = 1 := by
  have a := Q.presentation.basis.rSymbol_hexagon
  have b := Q.presentation.basis.rSymbolInv_hexagon
  rw [Q.presentation.assoc] at a b
  exact Symbols.untwisted Q.parameter.property a b Q.presentation.basis.isInverseBraiding

end Marking

/-- The fifth roots classify the actual models up to simultaneous inversion. -/
theorem tensor_iff (z w : Root) :
    IsTensorEquivalent ℂ (TensorModel z) (TensorModel w) ↔ (z : ℂ) = w ∨
      (z : ℂ) = (w : ℂ)⁻¹ := by
  rw [(tensorMarking z).tensor_iff w,parameter_tensorMarking]

theorem nonbraidable (z : Root) (h : (z : ℂ) ≠ 1) : IsEmpty (BraidedCategory (TensorModel z)) :=
  ⟨fun _ => h (by simpa using (tensorMarking z).untwisted)⟩

end CatLib.RepD10
