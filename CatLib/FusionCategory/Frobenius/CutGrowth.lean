/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:51:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutStepLoss

/-! # One comparison for every middle power in the auxiliary sum -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut.Family
open CategoryTheory MonoidalCategory Limits Module WordCoordinates ScalarLift
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {c : TensorCut C} {P B : C} (z : Family Word) {l : ℝ}

def grow (s : WordMoves Word) (hp : Word P) (n : ℕ) : Family Word where
  I := Fin n × z.I
  finite := inferInstance
  X i := P ⊗ z.X i.2
  Y i := z.Y i.2 ⊗ sectionWord (k := k) P i.1
  hx i := s.tensor hp (z.hx i.2)
  hy i := s.tensor (z.hy i.2) (section_mem (k := k) s hp _)

def powers (s : WordMoves Word) (hp : Word P) (m : ℕ) : Family Word where
  I := z.I
  finite := z.finite
  X i := P ⊗ z.X i
  Y i := z.Y i ⊗ sectionWord (k := k) P m
  hx i := s.tensor hp (z.hx i)
  hy i := s.tensor (z.hy i) (section_mem (k := k) s hp _)

variable {z} (hp : Word P) (q : P ⟶ B) [IsSplitEpi q]
    (hn : 𝟙 B ≠ 0) (hnp : 𝟙 P ≠ 0)
    (hs : Scales k c) (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    {a : t.Context c.F}
    (d : ∀ i, (tail a (s.tensor (z.hx i) (z.hy i))).Stages q)

include hn hnp hs hc hr in
theorem Upper.middle (ih : z.Upper t l) (m : ℕ)
    {b : (z.powers (k := k) s hp m).Pairs k c}
    (h : (z.powers (k := k) s hp m).Valid a b) :
    (z.powers (k := k) s hp m).cost (realAbv w) l b + (∑ i, (d i).change m) ≤ 0 := by
  let bc : z.Pairs k (c.surround P (sectionWord (k := k) P m)) :=
    fun i j => ((h i j).regroup hp (section_mem (k := k) s hp m) (z.hx i) (z.hy i) l).choose
  have hb := fun i j => ((h i j).regroup hp (section_mem (k := k) s hp m)
    (z.hx i) (z.hy i) l).choose_spec
  have hh : z.Valid (inner (c := c) a hp (section_mem (k := k) s hp m)) bc :=
    fun i j => (hb i j).1
  let := subPower_mono (k := k) q m hn
  let := dualMap_mono (k := k) q m
  obtain ⟨b',hb',hle⟩ := ih.refine hs hc hr q (dualMap (k := k) q m) (subPower (k := k) q m) hh
  refine le_trans (add_le_add ?_ ?_) hle
  · change z.total k (fun i j => (b i j).cost (realAbv w) l) ≤ _
    exact z.total_mono (fun i j => (hb i j).2.ge)
  · change z.total k (fun i j => detValue (realAbv w) ((d i).basis m j)
      ((d i).basis (m+1) j)) ≤ _
    apply total_mono
    intro i j
    obtain ⟨e,he⟩ := s.cross (s.tensor (z.hx i) (z.hy i))
    exact step_loss (c := c) a q hp m (s.tensor (z.hx i) (z.hy i)) e he j hnp (d i)
      (c.splits _ _ j (realAbv_nonarchimedean t.norm_nonarchimedean) q (dualMap (k := k) q m)
        (b' i j) (hb' i j).split) (hb' i j)

include hn hnp hs hc hr in
theorem Upper.all_middle (ih : z.Upper t l) (n : ℕ)
    {b : (z.grow (k := k) s hp n).Pairs k c}
    (h : (z.grow (k := k) s hp n).Valid a b) :
    (z.grow (k := k) s hp n).cost (realAbv w) l b +
      (∑ i, ∑ m : Fin n, (d i).change m) ≤ 0 := by
  unfold cost total
  erw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := z.I)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro m _
  exact ih.middle hp q hn hnp hs hc hr d m (b := fun i j => b (m,i) j) (fun i j => h (m,i) j)

end CatLib.Frobenius.TensorCut.Family
