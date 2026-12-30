/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:47:09 +08:00
-/
import CatLib.FusionCategory.DominantLifting
import CatLib.FusionCategory.LocalExtensionChains
import CatLib.FusionCategory.EtaleChainTransport

/-! # Chain lengths, endpoint indices and terminal condensations -/

open CategoryTheory CatLib CatLib.TensorFunctor CatLib.CondensableAlgebraClass
open scoped CategoryTheory.Obj ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section

universe v w
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{v} C] [FusionCategory k C] [BraidedCategory C]

example (x : CondensableAlgebraClass k C) :
    ∃ p : LTSeries (CondensableAlgebraClass k C), p.head = x ∧ IsMax p.last ∧
      (∀ i : Fin p.length, p i.castSucc ⋖ p i.succ) ∧
      (fpIndices p).length = (Order.coheight x).toNat ∧
      x.fpDim * (fpIndices p).prod = p.last.fpDim := by
  obtain ⟨p, rfl, len, last, _⟩ := exists_longest_series x
  refine ⟨p, rfl, last, p.covBy_of_length_eq_coheight_head len, ?_, ?_⟩
  · rw [length_fpIndices, ← len, ENat.toNat_natCast]
  · rw [prod_fpIndices, fpIndex, mul_div_cancel₀ _ p.head.fpDim_pos.ne']

example (x y : CondensableAlgebraClass k C) (h : x < y) (e : x.fpIndex y = 2) :
    x ⋖ y :=
  covBy_of_fpIndex_lt_four h (by rw [e]; norm_num)

section Equivalence
variable {D : Type*} [Category.{w} D] [FusionCategory k D] [BraidedCategory D]
    (E : LinearBraidedEquivalence k C D)

example (p : LTSeries (CondensableAlgebraClass k C)) :
    let q := E.condensableClasses.seriesEquiv p
    p.length = q.length ∧ fpIndices p = fpIndices q ∧
      (IsMax p.last ↔ IsMax q.last) ∧ Order.coheight p.head = Order.coheight q.head := by
  exact ⟨rfl, (fpIndices_map p _ E.condensableClasses.strictMono
    E.condensableClasses_fpIndex).symm, E.condensableClasses.isMax_apply.symm,
      (Order.coheight_orderIso E.condensableClasses _).symm⟩

example (x : CondensableAlgebraClass k C) (l : List ℝ) :
    Nonempty (terminalSeries x l) ↔ Nonempty (terminalSeries (E.condensableClasses x) l) :=
  (E.terminalSeriesEquiv x l).nonempty_congr

end Equivalence

section Relative
open CatLib.LocalModules
variable {A B : C} [MonObj A] [MonObj B] (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B)

example (u : A ⟶ B) [IsMonHom u] :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    letI := hb.1.1
    IsMax (of (fromExtension_connectedEtale k A u hb)) ↔ IsMax (of hb) := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let := hb.1.1
  rw [← Order.coheight_eq_zero, coheight_fromExtension, Order.coheight_eq_zero]

example :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    Order.krullDim (CondensableAlgebraClass k (LocalModules A)) = 0 ↔ IsMax (of ha) := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  rw [krullDim_condensableClasses k A ha, ← Order.coheight_eq_zero]
  exact WithBot.coe_eq_coe

example (l : List ℝ) (h : Nonempty (terminalSeries (of ha) l)) :
    letI := ha.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    ∃ p : LTSeries (CondensableAlgebraClass k (LocalModules A)),
      p.head = ⊥ ∧ IsMax p.last ∧ p.length = l.length ∧ p.last.fpDim = l.prod := by
  let := ha.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  obtain ⟨⟨p,head,last,rfl⟩⟩ := (terminalSeries_iff k A ha l).mp h
  exact ⟨p,head,last,(length_fpIndices p).symm,by rw [prod_fpIndices,head,fpIndex_bot]⟩

end Relative

section Dominant
variable [CharZero k] {D : Type*} [Category.{v} D]
    [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal] (dom : IsDominant F)
include dom a

example (l : List ℝ) :
    Nonempty (terminalSeries (of (induced_condensable (k := k) a)) l) ↔
      Nonempty (terminalSeries (⊥ : CondensableAlgebraClass k D) l) :=
  dom.terminalSeries_rightAdjoint_iff a (⊥ : CondensableAlgebraClass k D) l

example (x : CondensableAlgebraClass k D)
    (p : LTSeries (CondensableAlgebraClass k C)) (start : p.head = rightAdjoint a x) :
    ∃ q : LTSeries (CondensableAlgebraClass k D), q.head = x ∧ q.length = p.length ∧
      fpIndices q = fpIndices p ∧ rightAdjoint a q.last = p.last := by
  obtain ⟨q,head,rfl⟩ := dom.lift_rightAdjoint_series a x p start
  exact ⟨q,head,rfl,(fpIndices_map q _ (dom.strictMono_rightAdjoint a)
    (dom.fpIndex_rightAdjoint a)).symm, rfl⟩

end Dominant
