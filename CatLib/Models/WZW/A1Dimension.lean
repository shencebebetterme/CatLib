/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:48:48 +08:00
-/
module

public import CatLib.Modular.WZW.QuantumDimensions
public import CatLib.Models.WZW.SmallLevels

/-! # The rank-one Weyl product computes the Racah ribbon trace -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory

/-- With one positive root the dimension product is the usual sine ratio. -/
theorem Weight.qdim_A1 {k : ℕ} (a : Weight (.A 1) k) :
    a.qdim = SlTwo.qdim k (equivA1 k a) := by
  let : Unique (DynkinType.A 1).PositiveRoot := (DynkinType.A 1).positiveRootUnique rfl
  let : Fintype (DynkinType.A 1).PositiveRoot := (DynkinType.A 1).positiveRootFintype
  rw [qdim, weylSineProduct, Fintype.prod_unique, SlTwo.qdim_eq_div_sin]
  have e : (default : (DynkinType.A 1).PositiveRoot) =
      (DynkinType.A 1).simplePositive 0 := Subsingleton.elim _ _
  rw [e, rootValue_simple, rootValue_simple, DynkinType.shiftedLevel,
    DynkinType.dualCoxeter_A]
  norm_num [DynkinType.d, DynkinType.lacing, vacuum]
  rfl

/-- The rank-one model realizes the Weyl dimension product categorically. -/
theorem A1.trace_line_qdim (k : ℕ) (a : A1.Label k) :
    ((RibbonCategory.ribbon (C := A1.Category k)).trace (𝟙 (A1.line k a))).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ (A1.Category k)) := by
  rw [Weight.qdim_A1]
  exact A1.trace_line k a

end CatLib.WZW
