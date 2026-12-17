/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:52:29 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockDimension
public import CatLib.FusionCategory.Center.MultifusionColumn
public import CatLib.TensorCategory.Module.DualLinearAction
public import CatLib.TensorCategory.Module.MoritaReverse
public import CatLib.TensorCategory.Module.ExactPair
public import CatLib.TensorCategory.Module.DoubleDualExact

/-! # Realizing the category acting on a faithful column as a dual -/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [MultifusionCategory k C]
    {U : C} [Simple U] (u : Retract U (𝟙_ C))
attribute [local instance] blockFusion FusionCategory.reverseTensor

omit [IsAlgClosed k] [Simple U] in
/-- The column has finite semisimple objects, independently of connectedness. -/
theorem column_semisimple (X : Column u) : IsFiniteSemisimple X := by
  let := columnFinite k u
  exact FusionCenter.semisimple_of_injectives
    (FusionCenter.injective_of_fullyFaithful_to_multifusion k (column u).ι)
    (LocallyFinite.finite_length (k := k) X)

omit [IsAlgClosed k] [Simple U] in
/-- Simple labels in a column embed into those of the ambient category. -/
theorem column_rank_le : Nat.card (SimpleClass (Column u)) ≤ Nat.card (SimpleClass C) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let P := column u
  have simple (X : Column u) [Simple X] : Simple X.obj := by
    constructor
    intro Y f _
    let Y' : Column u := ⟨Y, P.prop_of_mono f X.property⟩
    let f' : Y' ⟶ X := P.homMk f
    let : Mono f' := P.ι.mono_of_mono_map (show Mono (P.ι.map f') from inferInstanceAs (Mono f))
    change IsIso (P.ι.map f') ↔ P.ι.map f' ≠ 0
    rw [isIso_iff_of_reflects_iso f' P.ι, ne_eq, P.ι.map_eq_zero_iff, Simple.mono_isIso_iff_nonzero]
  let l (i : SimpleClass (Column u)) := @SimpleClass.of C _ _ i.rep.obj (simple i.rep)
  apply Nat.card_le_card_of_injective l
  intro i j eq
  let := simple i.rep
  let := simple j.rep
  obtain ⟨a⟩ := SimpleClass.of_eq_iff.mp eq
  simpa only [SimpleClass.of_rep] using
    SimpleClass.of_eq_iff.mpr ⟨P.isoMk (X := i.rep) (Y := j.rep) a⟩

/-- After identifying a diagonal block with a given fusion category, the original
indecomposable multifusion category is the dual of the column over the reversed
fusion category. This retains the original linear tensor structure. -/
theorem exists_dual_of_column (hc : IsIndecomposableMultitensorCategory C)
    {A : Type w} [Category* A] [FusionCategory k A] (a : A ≌ Block u u)
    [a.functor.Monoidal] [a.functor.Linear k] :
    ∃ act : MonoidalLeftAction Aᴹᵒᵖ (Column u), letI := act
      ∃ lin : LinearModuleCategory Aᴹᵒᵖ (Column u) k, letI := lin
        ∃ t : C ≌ DualModuleCategory Aᴹᵒᵖ (Column u) k,
          t.functor.Linear k ∧ Nonempty t.functor.Monoidal := by
  let := columnLinear k u
  let := columnFinite k u
  let ex := columnExact k u
  let := DualModuleCategory.finiteMultitensorOfExact k ex
  let := DualModuleCategory.linearModuleCategory k ex
  let := FusionCenter.columnDualFusion k u
  let d := diagonalEquivalence k u
  let : d.functor.Monoidal := diagonalEquivalenceMonoidal k u
  let : d.functor.Linear k := diagonalEquivalenceLinear k u
  let : (a.trans d).functor.Linear k := inferInstanceAs ((a.functor ⋙ d.functor).Linear k)
  let : (a.trans d).functor.Monoidal := inferInstanceAs (a.functor ⋙ d.functor).Monoidal
  let s := MoritaDualEquivalence.ofReverse (C := C) (D := A) (M := Column u) k (a.trans d)
  let f := s.equiv.functor
  let := RestrictAction.action f (Column u)
  let lin := RestrictAction.linear (M := Column u) f k
  refine ⟨inferInstance, lin, ?_⟩
  let r := RestrictAction.restrictionExact f (Column u) (Column u) k
  let : r.IsEquivalence := RestrictAction.restrictionExact_isEquivalence f _ _ k
  let t := dualTensorFunctor k f (Column u)
  let : t.IsEquivalence := inferInstanceAs (reversedEquivalence r.asEquivalence).functor.IsEquivalence
  let h := DualModuleCategory.doubleDualIsEquivalenceOfFaithful k (column_faithful k u hc)
  let b := DualModuleCategory.doubleDualAction k C (Column u) ⋙ t
  exact ⟨b.asEquivalence, inferInstanceAs (b.Linear k), ⟨inferInstanceAs b.Monoidal⟩⟩

end CatLib.BlockMorita
