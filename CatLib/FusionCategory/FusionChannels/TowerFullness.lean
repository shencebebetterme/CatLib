/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:47:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorLinkPowers
public import CatLib.CategoryTheory.Semisimple.OneNew
public import CatLib.FusionCategory.FusionChannels.SimpleTensorator

/-! # Fullness on powers with at most one new simple at each step -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.defeqAttrib.useBackward true
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Linear k] {X Y : C} {X' Y' : D}
    {P : TensorLink F X X'} {Q : TensorLink F Y Y'}
set_option backward.isDefEq.respectTransparency false

/-- Sliding one copy across a map reduces fullness on the diagonal to
the first two steps and the two maps across a gap of two. -/
theorem diagonal_of_slide (P : ℕ → ℕ → Prop)
    (slide : ∀ i j, P (i+1) j ↔ P i (j+1))
    (zero : P 0 0) (one : P 1 1)
    (step : ∀ n, P (n+2) n → P n (n+2) → P (n+2) (n+2)) (n : ℕ) : P n n := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    cases n with
    | zero => exact one
    | succ n => exact step n ((slide (n+1) n).mpr ih) ((slide n (n+1)).mp ih)

/-- For a sliding relation the diagonal and the next diagonal suffice.
The assertion applies to powers of objects and powers of actions. -/
theorem all_of_slide (P : ℕ → ℕ → Prop)
    (slide : ∀ i j, P (i+1) j ↔ P i (j+1))
    (diag : ∀ n, P n n) (next : ∀ n, P n (n+1)) (n m : ℕ) : P n m := by
  have reduce (i j : ℕ) : P i j ↔ P 0 (j+i) := by
    induction i generalizing j with
    | zero => simp
    | succ i ih => rw [slide,ih,show j+1+i = j+(i+1) by omega]
  rw [reduce]
  let l := (m+n)/2
  rcases show m+n=l+l ∨ m+n=(l+1)+l by unfold l; omega with h|h
  · rw [h]
    exact (reduce l l).mp (diag l)
  · rw [h]
    exact (reduce l (l+1)).mp (next l)

omit [IsAlgClosed k] in
/-- Modulo maps factoring through Y the identity spans the endomorphism space. -/
theorem oneNew_full (h : Semisimple.OneNew k X Y) (a : P.FullPair Q) (b : Q.FullPair P) :
    P.FullPair P := by
  intro f
  exact h.induction (IsMultifusionCategory.semisimple (k := k) X)
    (IsMultifusionCategory.semisimple (k := k) Y) (P.Lifts P) (P.lift_zero P) (fun _ _ x y => x.add y)
    (fun c => P.lift_id.smul c) (fun u v => (a u).comp (b v)) f

omit [F.Additive] in
theorem simple_full (P : TensorLink F X X') [Simple X] : P.FullPair P := by
  intro f
  obtain ⟨c,h⟩ := (split_of_isAlgClosed C k X).surjective (End.of f)
  have eq : c • 𝟙 X = f := by simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom h
  rw [← eq]
  exact P.lift_id.smul c

theorem Dual.full [Simple X] [ExactPairing X X] [ExactPairing X' X'] (d : P.Dual)
    (h : ∀ n, Semisimple.OneNew k (tower X (n+2)) (tower X n)) (n : ℕ) :
    (P.power n).FullPair (P.power n) := by
  refine diagonal_of_slide (fun i j => (P.power i).FullPair (P.power j))
    (fun i j => d.slide (P.power i) (P.power j)) ?_ ?_
    (fun i a b => oneNew_full (h i) a b) n
  · let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    exact simple_full (unit F)
  · let : Simple (tower X 1) := Simple.of_iso (λ_ X)
    exact simple_full _

end CatLib.TensorLink
