/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:45:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutPieces

/-! # Comparing a finite family of words

The auxiliary direct sum in the comparison argument can be accounted
for by summing over a finite index set. The same context acts on every
member. Taking a subquotient of that context must precede choosing a
member or a simple label.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TensorCut
open CategoryTheory MonoidalCategory Limits Module
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

structure Family {C : Type*} (Word : C → Prop) where
  I : Type
  finite : Fintype I
  X : I → C
  Y : I → C
  hx : ∀ i, Word (X i)
  hy : ∀ i, Word (Y i)

attribute [instance] Family.finite

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {c : TensorCut C} {A B D E : C} (z : Family Word)

def Scales (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (c : TensorCut C) : Prop :=
  ∀ X, fusionFPDim k (c.F.obj X) = fusionFPDim k (c.F.obj (𝟙_ C)) * fusionFPDim k X

theorem Scales.start : Scales k (TensorCut.start C) := by
  intro X
  change fusionFPDim k X = fusionFPDim k (𝟙_ C) * _
  rw [fusionFPDim_unit, one_mul]

theorem Scales.surround (h : Scales k c) (A B : C) : Scales k (c.surround A B) := by
  intro X
  change fusionFPDim k (c.F.obj (A ⊗ (X ⊗ B))) =
    fusionFPDim k (c.F.obj (A ⊗ ((𝟙_ C) ⊗ B))) * _
  rw [h, h (A ⊗ ((𝟙_ C) ⊗ B)), fusionFPDim_tensor, fusionFPDim_tensor, fusionFPDim_tensor,
    fusionFPDim_tensor, fusionFPDim_unit]
  ring

namespace Family

abbrev Pairs (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {Word : C → Prop} (z : Family Word) (c : TensorCut C) :=
  ∀ i j, Pair k c (z.X i) (z.Y i) j

def Valid (a : t.Context c.F) (b : z.Pairs k c) : Prop := ∀ i j, Fits a (b i j)

def total (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {Word : C → Prop} (z : Family Word)
    (f : z.I → SimpleClass C → ℝ) := ∑ i, ∑ j, fusionFPDim k j.rep * f i j

def cost (v : AbsoluteValue k ℝ) (l : ℝ) (b : z.Pairs k c) :=
  z.total k (fun i j => (b i j).cost v l)

def Upper (t : WordCoordinates s p w) (l : ℝ) : Prop :=
  ∀ (c : TensorCut C), Scales k c → ∀ (a : t.Context c.F) (b : z.Pairs k c),
    z.Valid a b → z.cost (realAbv w) l b ≤ 0

theorem total_add (f g : z.I → SimpleClass C → ℝ) :
    z.total k (fun i j => f i j + g i j) = z.total k f + z.total k g := by
  simp only [total, mul_add, Finset.sum_add_distrib]

theorem total_mono {f g : z.I → SimpleClass C → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    z.total k f ≤ z.total k g :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (fusionFPDim_rep_pos k j).le

theorem base (t : WordCoordinates s p w) : z.Upper t (Real.log (t.K ^ 18 : ℝ≥0)) := by
  intro c _ a b h
  apply Finset.sum_nonpos
  intro i _
  apply Finset.sum_nonpos
  intro j _
  exact mul_nonpos_of_nonneg_of_nonpos (fusionFPDim_rep_pos k j).le
    ((h i j).width.bounds (realAbv_nonarchimedean t.norm_nonarchimedean)
      (pow_pos (zero_lt_one.trans_le t.one_le) _)).2

variable {z}
omit [IsAlgClosed k] [Fintype (SimpleClass C)]

theorem Valid.restrict {a : t.Context (c.surround D E).F}
    {b : z.Pairs k (c.surround D E)} (h : z.Valid a b)
    (f : A ⟶ D) (g : B ⟶ E) [IsSplitMono f] [IsSplitMono g] :
    ∃ d : z.Pairs k (c.surround A B), z.Valid (TensorCut.restrict (c := c) a f g) d ∧
      ∀ i j, (b i j).Restricts (realAbv w) (d i j) (c.move (k := k) (z.X i) (z.Y i) j f g) := by
  choose d hd hr using fun i j => (h i j).restrict f g
  exact ⟨d,hd,hr⟩

theorem Valid.quotient {a : t.Context (c.surround A B).F}
    {b : z.Pairs k (c.surround A B)} (h : z.Valid a b)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (f : A ⟶ D) (g : B ⟶ E) [IsSplitEpi f] [IsSplitEpi g] :
    ∃ (a' : t.Context (c.surround D E).F) (d : z.Pairs k (c.surround D E)), z.Valid a' d ∧
      ∀ i j, (b i j).Projects (realAbv w) (d i j) (c.move (k := k) (z.X i) (z.Y i) j f g) := by
  obtain ⟨a',ha⟩ := TensorCut.quotient (c := c) a hc hr f g
  choose d hd hp using fun i j => ha (z.hx i) (z.hy i) (b i j) (h i j)
  exact ⟨a',d,hd,hp⟩

end Family
end CatLib.Frobenius.TensorCut
