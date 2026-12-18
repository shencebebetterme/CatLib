/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:52:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitElimination
public import CatLib.Classification.RankTwo.ClosedSquare

/-! # Rank-two subcategories acting on arbitrary ambient simples

The rank-two classification bounds the diagonal term of the fusion
rule. A column of the resulting symmetric action matrix has at most
one off-diagonal entry, which must be one. This applies to every
module orbit in the ambient category, including nonconstant ones.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory FusionCenter BasedRingData
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem column {ι : Type*} [Fintype ι] (N : Matrix ι ι ℤ)
    (sym : N = N.transpose) {m : ℤ} (lo : 0 ≤ m) (hi : m ≤ 1)
    (sq : N * N = 1 + m • N) (x : ι) :
    ∑ j ∈ Finset.univ.erase x, N j x ^ 2 ≤ 1 := by
  have e := congrArg (fun A : Matrix ι ι ℤ => A x x) sq
  change (N * N) x x = (1 + m • N) x x at e
  rw [Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul] at e
  have ht (j : ι) : N x j * N j x = N j x ^ 2 := by
    have s : N x j = N j x := congrArg (fun A : Matrix ι ι ℤ => A x j) sym
    rw [s,pow_two]
  simp_rw [ht] at e
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at e
  by_cases t : N x x ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos lo t]
  have : 1 ≤ N x x := by omega
  nlinarith

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "I" => SimpleClass C

/-- A nonunit label generating a subcategory with just two simples. -/
def Quadratic (a : I) : Prop :=
  a ≠ u ∧ fusionDualClass ℂ a = a ∧ ∀ l, (B).Occurs a a l → l = u ∨ l = a

theorem coeff_eq (a i j : I) : (B).coeff a i j = simpleFusionMatrix ℂ a j i :=
  fusionClassBasis_mul_coeff ℂ a i j

theorem quadratic_matrix {a : I} (ha : Quadratic C a) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ 1 ∧ simpleFusionMatrix ℂ a * simpleFusionMatrix ℂ a =
      1 + m • simpleFusionMatrix ℂ a := by
  obtain ⟨ne,dual,cl⟩ := ha
  let e := (Fintype.equivFin (SimpleClass C)).symm
  let j := e.symm a
  let v := e.symm (u)
  have ej : e j = a := e.apply_symm_apply _
  have ev : e v = u := e.apply_symm_apply _
  have jne : j ≠ v := fun h => ne (ej.symm.trans ((congrArg e h).trans ev))
  have one : categoryTable ℂ e j j v = 1 := by
    have h := (categoryTable_laws ℂ e).coeff_unit j j
    simpa only [ej,dual,show e.symm a = j from rfl,ite_true] using h
  have out (l : I) (h : l ≠ u) (g : l ≠ a) : fusionMultiplicity ℂ a.rep a.rep l.rep = 0 := by
    by_contra nz
    apply (cl l ?_).elim h g
    rw [PositiveBasis.Occurs,coeff_eq]
    change (fusionMultiplicity ℂ a.rep a.rep l.rep : ℤ) ≠ 0
    exact_mod_cast nz
  have b := RankTwo.closed_square_multiplicity_le_one e ev jne one (by
    intro l hl gl
    change fusionMultiplicity ℂ (e j).rep (e j).rep (e l).rep = 0
    rw [ej]
    exact out _ (fun h => hl (e.injective (h.trans ev.symm))) (fun h => gl (e.injective (h.trans ej.symm))))
  change fusionMultiplicity ℂ (e j).rep (e j).rep (e j).rep ≤ 1 at b
  change fusionMultiplicity ℂ (e j).rep (e j).rep (e v).rep = 1 at one
  rw [ej] at b
  rw [ej,ev] at one
  refine ⟨_, Int.natCast_nonneg (fusionMultiplicity ℂ a.rep a.rep a.rep), by exact_mod_cast b, ?_⟩
  rw [simpleFusionMatrix_mul,← Finset.add_sum_erase _ _ (Finset.mem_univ (u)),one,
    Nat.cast_one,one_smul,simpleFusionMatrix_unit]
  congr 1
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)]
  intro l hl gl
  rw [out l (Finset.mem_erase.mp hl).1 gl,Nat.cast_zero,zero_smul]

theorem quadratic_reachable {a x y : I} (ha : Quadratic C a) (h : (B).Occurs a x y) :
    Reachable C x y := by
  intro V hx hy
  have ne : y ≠ x := fun e => hx (e ▸ hy)
  obtain ⟨m,lo,hi,e⟩ := quadratic_matrix C ha
  have sym := simpleFusionMatrix_dual ℂ a
  rw [ha.2.1] at sym
  have b := column _ sym lo hi e x
  let f (j : I) := (B).coeff a x j ^ 2
  have s : ∑ j ∈ Finset.univ.erase x, f j ≤ 1 := by simpa only [f,coeff_eq] using b
  have mem := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ y⟩
  rw [← Finset.add_sum_erase _ _ mem] at s
  have pos : 1 ≤ (B).coeff a x y := by
    have := (B).mul_nonneg a x y
    change 0 ≤ (B).coeff a x y at this
    exact (show 0 < (B).coeff a x y from lt_of_le_of_ne this (Ne.symm h))
  have rest : 0 ≤ ∑ j ∈ (Finset.univ.erase x).erase y, f j :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have v : f y = (B).coeff a x y ^ 2 := rfl
  have one : (B).coeff a x y = 1 := by nlinarith
  apply crosses_of_one C hx hy one
  intro j hj hj'
  by_contra g
  have mem' := Finset.mem_erase.mpr ⟨g, Finset.mem_erase.mpr ⟨show j ≠ x from
    fun e => hx (e ▸ hj), Finset.mem_univ _⟩⟩
  have b' := Finset.single_le_sum (f := f) (fun _ _ => sq_nonneg _) mem'
  have p : 0 < f j := sq_pos_of_ne_zero hj'
  nlinarith

end CatLib.Frobenius.Tower
