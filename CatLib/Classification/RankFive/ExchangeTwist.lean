/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:17:28 +08:00
-/
module

public import CatLib.Classification.RankFive.FibonacciExchange
public import CatLib.FusionCategory.Dimension.GoldenRatio
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.ModularHeight.BlockGram
public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.TensorCategory.Equivariantization.InvariantRibbon

/-! # The twist of the orbit object of dimension twice the golden ratio

Both exchanged factors have the same twist. A simple of dimension
twice the golden ratio must contain a Fibonacci generator after
forgetting equivariance, so its twist recovers that common value.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.SquareFactors
open CategoryTheory MonoidalCategory FusionCenter CategoricalGroupAction EquivariantObject
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (P : SquareFactors C)

theorem generator_occurs (Y : C) (dim : fusionFPDim ℂ Y = 2 * φ) :
    ∃ i, (i = 1 ∨ i = 2) ∧ Module.finrank ℂ ((P.index i).rep ⟶ Y) ≠ 0 := by
  by_contra! none
  rw [fusionFPDim_sum_simples,← Equiv.sum_comp P.index] at dim
  let a (i : Fin 4) := Module.finrank ℂ ((P.index i).rep ⟶ Y)
  have c : ((a 0 + a 3 : ℕ) : ℝ) + (a 3 : ℝ) * φ = (↑(0 : ℕ) : ℝ) + (↑(2 : ℕ) : ℝ) * φ := by
    simp only [Fin.sum_univ_four,P.dimensions_fp,none 1 (.inl rfl),none 2 (.inr rfl)] at dim
    simp at dim
    dsimp [a]
    push_cast
    linarith
  obtain ⟨h,j⟩ := GoldenRatio.coeff_nat c
  omega

variable {G A : Type*} [Group G] [Fintype G] [Category* A] [FusionCategory ℂ A]
    [BraidedCategory A] [BraidedCategory C]
    [CategoricalGroupAction G C] [TensorGroupAction ℂ G C] [IsBraidedGroupAction G C]

theorem exchange_twist [Subsingleton (PivotalStructure A)]
    (e : LinearBraidedEquivalence ℂ A (EquivariantObject G C))
    (two : Fintype.card G = 2) (five : Nat.card (SimpleClass A) = 5)
    (r : RibbonStructure C) (s : RibbonStructure A)
    (x : SimpleClass A) (dim : fusionFPDim ℂ x.rep = 2 * φ) :
    twistScalar ℂ r (P.index 1) = twistScalar ℂ s x := by
  let := P.uniquePivot
  have inv (g : G) : TensorCategory.PreservesTwist (act C g) r.θ r.θ := by
    let := IsBraidedGroupAction.braidedFunctor (C := C) g
    exact r.map_of_unique_pivot r (act C g)
  let t := ribbonOfInvariant G r inv
  let Y := e.equiv.functor.obj x.rep
  have tw : r.θ.hom.app Y.obj = twistScalar ℂ s x • 𝟙 _ := by
    rw [← forget_ribbonOfInvariant G r inv Y]
    change (forget G C).map (t.θ.hom.app (e.equiv.functor.obj x.rep)) = _
    rw [← s.map_of_unique_pivot t e.equiv.functor,← twistScalar_smul_id ℂ,
      Functor.map_smul]
    erw [e.equiv.functor.map_id,Functor.map_smul,(forget G C).map_id]
    rfl
  have dy : fusionFPDim ℂ Y.obj = 2 * φ := by
    rw [fpDim_forget ℂ]
    exact (fusionFPDim_map ℂ e.equiv.functor (fun U V => (Functor.Monoidal.μIso _ U V).symm)
      (Functor.Monoidal.εIso _).symm x.rep).trans dim
  obtain ⟨i,hi,occ⟩ := P.generator_occurs Y.obj dy
  have val : twistScalar ℂ r (P.index i) = twistScalar ℂ s x := by
    by_contra ne
    exact occ (ModularHeight.hom_zero_of_scalar_ne r.θ.hom
      (twistScalar_smul_id ℂ r (P.index i)).symm tw ne)
  rcases hi with rfl|rfl
  · exact val
  · exact (P.twists_of_rank_five e two five r).trans val

end CatLib.Fibonacci.SquareFactors
