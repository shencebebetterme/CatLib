/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:07:12 +08:00
-/
module

public import CatLib.LieTheory.SerreRelations
public import CatLib.HopfAlgebra.Quantum.Cartan.FiniteType

/-! # Triangular spanning for a Lie algebra given by Serre generators

Use root coordinates to grade the positive and negative nested brackets.
Commuting a generator through a word on the opposite side gives a sum
of shorter words or a Cartan element. No dimension or independence
assumption on the Serre generators is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Serre
open QuantumGroup
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] (C : CartanDatum I)
local notation "A" => Matrix.of C.A
local notation "L" => Matrix.ToLieAlgebra k (Matrix.of C.A)

/-- The two signs correspond to raising and lowering, respectively. -/
def stepGen (b : Bool) (i : I) : L :=
  if b then genE k A i else genF k A i

def stepDegree (b : Bool) (i : I) : I → ℤ :=
  if b then Pi.single i 1 else -Pi.single i 1

/-- A nonempty, right-nested word in generators of a single sign. -/
inductive Word (b : Bool) : (I → ℤ) → L → Prop
  | atom (i : I) : Word b (stepDegree b i) (stepGen k C b i)
  | cons (i : I) {μ : I → ℤ} {x : L} (w : Word b μ x) :
      Word b (μ + stepDegree b i) ⁅stepGen k C b i,x⁆

/-- Homogeneous linear span on one side, including the Cartan space at zero. -/
def side (b : Bool) (μ : I → ℤ) : Submodule k L :=
  Submodule.span k {x | Word k C b μ x ∨ (μ = 0 ∧ x ∈ Set.range (genH k A))}

/-- The piece of root degree `μ` in the triangular spanning family. -/
def piece (μ : I → ℤ) : Submodule k L :=
  side k C true μ ⊔ side k C false μ

variable {μ : I → ℤ} {x : Matrix.ToLieAlgebra k (Matrix.of C.A)}

private theorem word_sign {b : Bool} (h : Word k C b μ x) :
    if b then 0 < μ else μ < 0 := by
  have pos (i : I) : (0 : I → ℤ) < Pi.single i 1 := by
    refine lt_of_le_of_ne ?_ (fun e => ?_)
    · intro j
      simp [Pi.single_apply]
      split <;> simp
    · simpa using congrFun e i
  induction h with
  | atom i =>
    cases b <;> simp [stepDegree,pos]
  | cons i h ih =>
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,stepDegree] at ih ⊢
    · simpa only [add_zero] using add_lt_add ih (neg_neg_of_pos (pos i))
    · exact add_pos ih (pos i)

private theorem side_le_piece (b : Bool) (μ : I → ℤ) : side k C b μ ≤ piece k C μ := by
  cases b
  · exact le_sup_right
  · exact le_sup_left

theorem word_mem_piece {b : Bool} (h : Word k C b μ x) : x ∈ piece k C μ :=
  side_le_piece k C b μ (Submodule.subset_span (Or.inl h))

theorem piece_zero_eq_span :
    piece k C 0 = Submodule.span k (Set.range (genH k A)) := by
  have eq (b : Bool) : side k C b 0 = Submodule.span k (Set.range (genH k A)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono fun y hy => Or.inr ⟨rfl,hy⟩)
    rintro y (h|⟨_,hy⟩)
    · have z := word_sign k C h
      cases b <;> simp at z
    · exact Submodule.subset_span hy
  rw [piece,eq,eq,sup_idem]

theorem piece_sign (hx : x ∈ piece k C μ) (hne : x ≠ 0) : 0 ≤ μ ∨ μ ≤ 0 := by
  by_contra h
  have le (b : Bool) : side k C b μ ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro y (hy|⟨rfl,_⟩)
    · have s := word_sign k C hy
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at s
      · exact (h (.inr s.le)).elim
      · exact (h (.inl s.le)).elim
    · exact (h (.inl le_rfl)).elim
  exact hne (show x ∈ (⊥ : Submodule k L) from (sup_le (le true) (le false)) hx)

variable [Fintype I]

private theorem lie_step (b : Bool) (i j : I) :
    ⁅genH k A i,stepGen k C b j⁆ = C.toWeight (stepDegree b j) i • stepGen k C b j := by
  have h := isSerreFamily_gen (k := k) («A» := A)
  cases b
  · simp only [stepDegree,stepGen,Bool.false_eq_true,↓reduceIte,CartanDatum.toWeight_neg,
      CartanDatum.toWeight_single,Pi.neg_apply,neg_smul]
    exact h.lie_H_F i j
  · simp only [stepDegree,stepGen,↓reduceIte,CartanDatum.toWeight_single]
    exact h.lie_H_E i j

private theorem lie_word {b : Bool} (h : Word k C b μ x) (i : I) :
    ⁅genH k A i,x⁆ = C.toWeight μ i • x := by
  induction h with
  | atom j => exact lie_step k C b i j
  | cons j h ih =>
    rw [leibniz_lie,lie_step,ih,zsmul_lie,lie_zsmul,CartanDatum.toWeight_add,
      Pi.add_apply,add_smul,add_comm]

private theorem lie_side {b : Bool} (h : x ∈ side k C b μ) (i : I) :
    ⁅genH k A i,x⁆ = C.toWeight μ i • x := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    rcases hy with h|⟨rfl,j,rfl⟩
    · exact lie_word k C h i
    · rw [CartanDatum.toWeight_zero,Pi.zero_apply,zero_smul]
      exact (isSerreFamily_gen (k := k) («A» := A)).lie_H_H i j
  | zero => rw [lie_zero,smul_zero]
  | add y z _ _ hy hz => rw [lie_add,hy,hz,smul_add]
  | smul c y _ h => rw [lie_smul,h,smul_comm]

theorem lie_H_of_mem_piece (hx : x ∈ piece k C μ) (i : I) :
    ⁅genH k A i,x⁆ = C.toWeight μ i • x := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [lie_add,lie_side k C hy,lie_side k C hz,smul_add]

private theorem lie_step_H (b : Bool) (i j : I) :
    ⁅stepGen k C b i, genH k A j⁆ ∈ side k C b (stepDegree b i) := by
  rw [← lie_skew,lie_step]
  rw [← Int.cast_smul_eq_zsmul k]
  exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (.atom i))))

private theorem lie_same (b : Bool) (i : I) (hx : x ∈ side k C b μ) :
    ⁅stepGen k C b i,x⁆ ∈ side k C b (μ + stepDegree b i) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with h|⟨rfl,j,rfl⟩
    · exact Submodule.subset_span (Or.inl (.cons i h))
    · rw [zero_add]
      exact lie_step_H k C b i j
  | zero => rw [lie_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [lie_add]; exact add_mem hy hz
  | smul c y _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h

omit [Fintype I] in
private theorem opposite (b : Bool) (i j : I) :
    ⁅stepGen k C (!b) i,stepGen k C b j⁆ =
      if i = j then (if b then -genH k A i else genH k A i) else 0 := by
  have h := isSerreFamily_gen (k := k) («A» := A)
  cases b
  · split
    · subst j
      exact h.lie_E_F_self i
    · exact h.lie_E_F_ne i j ‹_›
  · change ⁅genF k A i,genE k A j⁆ = _
    rw [← lie_skew]
    split
    · subst j
      rw [h.lie_E_F_self]
      rfl
    · rw [h.lie_E_F_ne j i (Ne.symm ‹_›),neg_zero]

omit [Fintype I] in
private theorem step_cancel (b : Bool) (i : I) :
    stepDegree b i + stepDegree (!b) i = 0 := by
  cases b <;> simp [stepDegree]

private theorem lie_opposite_word {b : Bool} (i : I) (hx : Word k C b μ x) :
    ⁅stepGen k C (!b) i,x⁆ ∈ side k C b (μ + stepDegree (!b) i) := by
  induction hx with
  | atom j =>
    rw [opposite]
    split
    · subst j
      rw [step_cancel]
      have mem : genH k A i ∈ side k C b 0 := Submodule.subset_span (Or.inr ⟨rfl,i,rfl⟩)
      split
      · exact neg_mem mem
      · exact mem
    · exact zero_mem _
  | @cons j ν y h ih =>
    rw [leibniz_lie,opposite]
    apply add_mem
    · split
      · subst j
        rw [add_assoc,step_cancel,add_zero]
        have mem : ⁅genH k A i,y⁆ ∈ side k C b ν := by
          rw [lie_word k C h,← Int.cast_smul_eq_zsmul k]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl h))
        split
        · rw [neg_lie]
          exact neg_mem mem
        · exact mem
      · rw [zero_lie]
        exact zero_mem _
    · rw [add_right_comm]
      exact lie_same k C b j ih

private theorem lie_step_side (b c : Bool) (i : I) (hx : x ∈ side k C b μ) :
    ⁅stepGen k C c i,x⁆ ∈ piece k C (μ + stepDegree c i) := by
  rcases show c = b ∨ c = !b by cases b <;> cases c <;> decide with rfl|rfl
  · exact side_le_piece k C _ _ (lie_same k C _ i hx)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with h|⟨rfl,j,rfl⟩
    · exact side_le_piece k C _ _ (lie_opposite_word k C i h)
    · rw [zero_add]
      exact side_le_piece k C _ _ (lie_step_H k C _ _ _)
  | zero => rw [lie_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [lie_add]; exact add_mem hy hz
  | smul d y _ h => rw [lie_smul]; exact Submodule.smul_mem _ d h

private theorem lie_step_piece (b : Bool) (i : I) (hx : x ∈ piece k C μ) :
    ⁅stepGen k C b i,x⁆ ∈ piece k C (μ + stepDegree b i) := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [lie_add]
  exact add_mem (lie_step_side k C true b i hy) (lie_step_side k C false b i hz)

theorem lie_E_mem_piece (hx : x ∈ piece k C μ) (i : I) :
    ⁅genE k A i,x⁆ ∈ piece k C (μ + Pi.single i 1) :=
  lie_step_piece k C true i hx

theorem lie_F_mem_piece (hx : x ∈ piece k C μ) (i : I) :
    ⁅genF k A i,x⁆ ∈ piece k C (μ - Pi.single i 1) :=
  lie_step_piece k C false i hx

/-- The homogeneous one-sided words and the Cartan generators span the
Serre algebra. The simultaneous stabilizer condition ensures the bracket
is closed without expanding arbitrary pairs of Lie words. -/
theorem iSup_piece_eq_top : (⨆ μ, piece k C μ) = ⊤ := by
  let P := ⨆ μ, piece k C μ
  let S : LieSubalgebra k L := {
    carrier := {x | x ∈ P ∧ ∀ y ∈ P, ⁅x,y⁆ ∈ P}
    zero_mem' := ⟨P.zero_mem,fun y _ => by rw [zero_lie]; exact P.zero_mem⟩
    add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1,fun z hz => by
      rw [add_lie]; exact add_mem (hx.2 z hz) (hy.2 z hz)⟩
    smul_mem' := fun c _ hx => ⟨P.smul_mem _ hx.1,fun y hy => by
      rw [smul_lie]; exact P.smul_mem c (hx.2 y hy)⟩
    lie_mem' := fun {x y} hx hy => ⟨hx.2 y hy.1,fun z hz => by
      rw [lie_lie]; exact sub_mem (hx.2 _ (hy.2 z hz)) (hy.2 _ (hx.2 z hz))⟩ }
  have mem (b : Bool) (i : I) : stepGen k C b i ∈ S := by
    refine ⟨Submodule.mem_iSup_of_mem (stepDegree b i) (word_mem_piece k C (b := b) (.atom i)),
      fun y hy => ?_⟩
    exact Submodule.iSup_induction _ (motive := fun z => ⁅stepGen k C b i,z⁆ ∈ P) hy
      (fun ν _ hz => Submodule.mem_iSup_of_mem _ (lie_step_piece k C b i hz))
      (by rw [lie_zero]; exact P.zero_mem) (fun _ _ hu hv => by rw [lie_add]; exact add_mem hu hv)
  exact top_unique fun y _ => (eq_top_of_genE_genF_mem A S (mem true) (mem false) y).1

end CatLib.Serre
