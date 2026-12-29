/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:07:14 +08:00
-/
import CatLib.Classification.Modular.WittFieldCoordinates

/-! # Ordinary and super-Witt classes without a choice of complex scalars -/

noncomputable section
open CategoryTheory CatLib CatLib.Witt CatLib.LowRankModular
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

example {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (h : Nat.card (SimpleClass C) = 5) : Nonempty (RibbonStructure C) :=
  ribbon_of_rank_le_five_over k h.le

example (X : NondegenerateBraidedFusion k) (hi : Nat.card (SimpleClass X.C) ≤ 5) :
    (∃! i : GeneratorLabel, i.valueOver k = X.wittClass) ∧
      ∃! a, (wittCoordinatesOver k a).val = X.wittClass :=
  ⟨unique_generator_over X hi,unique_coordinates_over X hi⟩

example : Nat.card (wittAtOver k 2) = 6 ∧ Nat.card (wittAtOver k 3) = 16 ∧
    Nat.card (wittAtOver k 4) = 30 ∧ Nat.card (wittAtOver k 5) = 20 :=
  witt_counts_over k

example : Nat.card (superWittAtOver k 2) = 5 ∧ Nat.card (superWittAtOver k 3) = 9 ∧
    Nat.card (superWittAtOver k 4) = 19 ∧ Nat.card (superWittAtOver k 5) = 20 :=
  super_counts_over k

example : Nat.card (Quotient (Setoid.ker (WittModelsOver.witt (k:=k) (l:=2)))) = 70 ∧
    Nat.card (Quotient (Setoid.ker (WittModelsOver.superWitt (k:=k) (l:=2)))) = 50 :=
  WittModelsOver.card_classes k le_rfl

example (A B : WittModelsOver k 1) :
    A.superWitt = B.superWitt ↔ A.index.project = B.index.project :=
  (WittModelsOver.superClassification k (by decide : 1 ≤ 2)).equiv_iff A B

example (j : GeneratorLabel) (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 5) :
    j.valueOver k ∈ wittAtOver k n ↔ j.Occurs n :=
  j.mem_over_iff k lo hi

example (x : Fin 16 → ℤ) (a : ZMod 16) (b : ZMod 2) (c : ZMod 4) (d e : ZMod 2) :
    SuperWitt.baseChange k (wittCoordinatesOver k (x,(a,b),c,d,e)).val =
      (superCoordinatesOver k (x,b,c,d,e)).val :=
  baseChange_wittCoordinatesOver k x ((a,b),c,d,e)

example : Nat.card (finitePartOver k) = 512 ∧
    Nat.card ((finitePartOver k).map (SuperWitt.baseChange k)) = 32 :=
  card_finitePartOver k

example {X : Model k} (a : IsCompletelyAnisotropic k X.C)
    (h : Nat.card (SimpleClass X.C) ≤ 5) : IsOfFinAddOrder (classOf X) ↔ IsNilpotentFusion X.C :=
  torsion_over_iff_nilpotent (X:=X)
    ((NondegenerateBraidedFusion.wittClass_model X) ▸ witt_mem_over X h) a

#print axioms CatLib.LowRankModular.ribbon_of_rank_le_five_over
#print axioms CatLib.LowRankModular.fieldComparison_wittAt
#print axioms CatLib.LowRankModular.WittModelsOver.card_classes
#print axioms CatLib.LowRankModular.baseChange_wittCoordinatesOver
#print axioms CatLib.LowRankModular.card_finitePartOver
#print axioms CatLib.LowRankModular.torsion_over_iff_nilpotent
