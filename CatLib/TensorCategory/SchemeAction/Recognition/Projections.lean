/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:54:36 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Lift

/-! # Extracting all linear forms on the value at the unit -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace Recognition
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {V W : FiniteModuleRep k H}
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] algebra
variable {C D : Type*} [Category.{u} C] [Category.{u} D] [MonoidalCategory C]
  [TensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} [F.Monoidal] {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)

open Preadditive

omit [MonoidalLeftAction (FiniteModuleRep k H) D] [FiniteDimensional k H] in
theorem projections {E : Type u} [AddCommGroup E] [Module k E] [FiniteDimensional k E] {X : D}
    (p : E →ₗ[k] (X ⟶ 𝟙_ D))
    (h : ∀ (Y : D) (b : E →ₗ[k] (Y ⟶ 𝟙_ D)), ∃! f : Y ⟶ X, ∀ e, f ≫ p e = b e) :
    Function.Surjective p := by
  let d := Module.finBasis k E
  let q (i : Fin (Module.finrank k E)) := (d.coord i).smulRight (𝟙 (𝟙_ D))
  let u i := (h (𝟙_ D) (q i)).choose
  have w (i) (e : E) : u i ≫ p e = d.coord i e • 𝟙 _ := (h _ (q i)).choose_spec.1 e
  have r : ∑ i, p (d i) ≫ u i = 𝟙 X := by
    apply (h X p).unique _ (fun e => id_comp _)
    intro e
    rw [sum_comp]
    have a := congrArg p (d.sum_repr e)
    rw [map_sum] at a
    refine Eq.trans (Finset.sum_congr rfl ?_) a
    intro i _
    rw [assoc,w,Linear.comp_smul,comp_id]
    exact (map_smul p _ _).symm
  intro f
  refine ⟨∑ i, IsSumOfTensorUnits.scalar k (u i ≫ f) • d i,?_⟩
  rw [map_sum]
  conv_rhs => rw [← id_comp f,← r,sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [assoc,map_smul]
  conv_rhs => rw [← TensorExactSequence.scalar_smul k (u i ≫ f),Linear.comp_smul,comp_id]

end Recognition
end CatLib.SchemeAction