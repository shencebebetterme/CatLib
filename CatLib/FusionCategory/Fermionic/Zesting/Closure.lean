/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:50:53 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Charge
public import CatLib.FusionCategory.Fermionic.Zesting.Unitary
public import CatLib.FusionCategory.Fermionic.UnitaryModels

/-! # The zested unitary modular closure with its original marking -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ} (i : LinearBraidedEmbedding ℂ B.C X.C)
variable (h : SuperWitt.IsMinimalExtension B X i)
local notation "H" => isFermion i
local notation "F" => includePiece (H) X.nd
local notation "L" => labels (H) X.nd
open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem composed {A D E : Type*} [Category* A] [Category* D] [Category* E]
    [MonoidalCategory A] [MonoidalCategory D] [MonoidalCategory E]
    [DaggerCategory A] [DaggerCategory D] [DaggerCategory E]
    {J : A ⥤ D} {K : D ⥤ E} [J.Monoidal] [K.Monoidal]
    (u : Unitary.IsUnitary J) (v : Unitary.IsUnitary K) : Unitary.IsUnitary (J ⋙ K) where
  map g := by rw [Functor.comp_map,Functor.comp_map,u.map,v.map]
  unit := by
    change dagger (ε K ≫ K.map (ε J)) = K.map (η J) ≫ η K
    rw [DaggerCategory.dagger_comp,← v.map,u.unit,v.unit]
  tensor Y Z := by
    change dagger (μ K _ _ ≫ K.map (μ J Y Z)) = K.map (δ J Y Z) ≫ δ K _ _
    rw [DaggerCategory.dagger_comp,← v.map,u.tensor,v.tensor]

variable [CStarCategory B.C] [c : CStarCategory X.C] [u : UnitaryMonoidalCategory X.C]

@[instance_reducible] def unitary : UnitaryBraidedFusionCategory (model i).C := by
  let := UnitaryFusionCategory.ofExisting X.C
  let : UnitaryBraidedFusionCategory X.C := {
    toBraidedFusionCategory := X.fusion
    cstar := c
    unitaryMonoidal := u
    braiding_unitary := Unitary.automatic_braiding }
  exact unitaryBraided (H) X.nd

theorem unitaryMarking (a : Unitary.IsUnitary i.F) :
    letI := unitary i
    Unitary.IsUnitary (marking i).F := by
  let := UnitaryFusionCategory.ofExisting X.C
  let : UnitaryBraidedFusionCategory X.C := {
    toBraidedFusionCategory := X.fusion
    cstar := c
    unitaryMonoidal := u
    braiding_unitary := Unitary.automatic_braiding }
  let := unitary i
  have w : Unitary.IsUnitary (liftEven (H) i (neutral i)) :=
    { map := fun g => Piece.ext (a.map g)
      unit := Piece.ext a.unit
      tensor := fun Y Z => Piece.ext (a.tensor Y Z) }
  have v : Unitary.IsUnitary (F) := by
    refine ⟨?_,?_,?_⟩
    · intro Y Z g
      funext x y
      rfl
    · exact DaggerCategory.dagger_id _
    · intro Y Z
      funext x y
      exact DaggerCategory.dagger_id (Y ⊗ Z)
  exact composed w v

include h in
theorem closure {r : RibbonStructure X.C} (pr : PositiveRibbon r) (a : Unitary.IsUnitary i.F) :
    letI := unitary i
    ∃ s : RibbonStructure (model i).C, IsUnitaryRibbon s ∧ s.IsModular ℂ ∧
      SuperWitt.IsMinimalExtension B (model i) (marking i) ∧ Unitary.IsUnitary (marking i).F ∧
      Witt.classOf (model i) ≠ Witt.classOf X := by
  let := unitary i
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨s,ps⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (pseudoUnitary i h (pseudoUnitary_iff_positiveRibbon.mpr ⟨r,pr⟩))
  exact ⟨s,(isUnitaryRibbon_iff_positive s).mpr ps,
    s.isModular_iff_isMugerNondegenerate.mpr (model i).nd,minimal i h,unitaryMarking i a,
    distinct i h pr ps⟩

end CatLib.Fermionic.Zest