/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:40:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.IntegralWeight

/-! # Intertwiners preserve the full integral weights

Although powers of a root of unity do not separate the integral
degrees, the complete sequence of toral binomials does. Shift the
two coordinates into the nonnegative integers, then compare at the
larger of the two degrees. The two values are zero and one if the
original coordinates differ.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}

/-- The whole sequence of Gaussian binomials distinguishes its upper index. -/
theorem choose_injective (q : kˣ) : Function.Injective (quantumChoose q) := by
  intro m n h
  rcases lt_trichotomy m n with hmn | he | hnm
  · have e := congrFun h n
    rw [quantumChoose_eq_zero _ hmn, quantumChoose_self] at e
    exact (zero_ne_one e).elim
  · exact he
  · have e := congrFun h m
    rw [quantumChoose_self, quantumChoose_eq_zero _ hnm] at e
    exact (one_ne_zero e).elim

namespace WeightModule.HasIntegralWeights
variable {X Y : WeightModule D} (hx : X.HasIntegralWeights) (hy : Y.HasIntegralWeights)

private theorem exists_shift (Y : WeightModule D) (i : ι) (b : ℤ) :
    ∃ c : ℤ, 0 ≤ b + c ∧ ∀ j, 0 ≤ Y.p.degree j i + c := by
  let := Y.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k Y.obj.V)
  let s := insert b (Finset.univ.image fun j => Y.p.degree j i)
  have hs : s.Nonempty := ⟨b,Finset.mem_insert_self _ _⟩
  refine ⟨-s.min' hs, ?_, ?_⟩
  · have := s.min'_le b (Finset.mem_insert_self _ _)
    omega
  · intro j
    have := s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun l => Y.p.degree l i) (Finset.mem_univ j)))
    omega

include hx in
theorem basis (j : X.Index) : X.IntegralWeight (X.p.degree j) (X.p.basis j) :=
  hx _ _ (by rw [WeightBasis.proj_basis, ite_eq_left rfl])

include hy in
/-- A shift making all weights nonnegative puts the toral binomial into diagonal form. -/
theorem binomial_repr (i : ι) (c : ℤ) (hc : ∀ j, 0 ≤ Y.p.degree j i + c)
    (t : ℕ) (y : Y.obj.V) (j : Y.Index) :
    Y.p.basis.repr (Y.obj.ρ (toralBinomial D i c t) y) j =
      quantumChoose (D.param i) (Y.p.degree j i + c).toNat t * Y.p.basis.repr y j := by
  let := Y.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k Y.obj.V)
  have act (l : Y.Index) := (hy.basis l).binomial i c (Y.p.degree l i + c).toNat t
    (Int.toNat_of_nonneg (hc l)).symm
  nth_rw 1 [← Y.p.basis.sum_repr y]
  simp only [map_sum, map_smul, act, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  simp [mul_comm]

include hx hy in
/-- An arbitrary module intertwiner preserves the integral weight grading. -/
theorem preserves (f : X.obj ⟶ Y.obj) : X.p.Preserves Y.p f := by
  intro j l h
  funext i
  obtain ⟨c,hc,hd⟩ := exists_shift Y i (X.p.degree j i)
  have e : quantumChoose (D.param i) (Y.p.degree l i + c).toNat =
      quantumChoose (D.param i) (X.p.degree j i + c).toNat := by
    funext t
    apply mul_right_cancel₀ h
    rw [← hy.binomial_repr i c hd, ← f.comm,
      (hx.basis j).binomial i c _ t (Int.toNat_of_nonneg hc).symm, map_smul, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
  have := choose_injective _ e
  have := hd l
  omega

include hx hy in
theorem mem (f : X.obj ⟶ Y.obj) : f ∈ homSubmodule X Y :=
  (mem_iff f).mpr (hx.preserves hy f)

/-- Forgetting the grading is fully faithful on modules with integral Cartan characters. -/
def homEquiv (hx : X.HasIntegralWeights) (hy : Y.HasIntegralWeights) :
    (X ⟶ Y) ≃ₗ[k] (X.obj ⟶ Y.obj) where
  toFun f := f.val
  invFun f := ⟨f,hx.mem hy f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hx

/-- A toral operator killing a chosen basis line while fixing the requested weight.
The common shift ensures that the operator is diagonal on every other basis line. -/
private theorem separator (a : ι → ℤ) (l : X.Index) (hl : X.p.degree l ≠ a) :
    ∃ r, X.obj.ρ r (X.p.basis l) = 0 ∧
      (∀ j, X.p.degree j = a → X.obj.ρ r (X.p.basis j) = X.p.basis j) ∧
      ∀ j, ∃ z : k, X.obj.ρ r (X.p.basis j) = z • X.p.basis j := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hl
  obtain ⟨c,hc,hd⟩ := exists_shift X i (a i)
  have hn : (a i + c).toNat ≠ (X.p.degree l i + c).toNat := by have := hd l; omega
  obtain ⟨t,ht⟩ := Function.ne_iff.mp ((choose_injective (D.param i)).ne hn)
  let f := fun b : ι → ℤ => quantumChoose (D.param i) (b i + c).toNat t
  let b := X.p.degree l
  let u := toralBinomial D i c t
  let r := (f a - f b)⁻¹ • (u - f b • (1 : Specialized D))
  have act (j : X.Index) : X.obj.ρ r (X.p.basis j) =
      ((f a - f b)⁻¹ * (f (X.p.degree j) - f b)) • X.p.basis j := by
    have e : X.obj.ρ u (X.p.basis j) = f (X.p.degree j) • X.p.basis j :=
      (hx.basis j).binomial _ _ _ _ (Int.toNat_of_nonneg (hd j)).symm
    unfold r
    rw [map_smul, map_sub, map_smul, map_one, LinearMap.smul_apply,
      LinearMap.sub_apply, e, LinearMap.smul_apply, Module.End.one_apply, ← sub_smul, smul_smul]
  refine ⟨r, ?_, ?_, fun j => ⟨_,act j⟩⟩
  · rw [act, show X.p.degree l = b from rfl, sub_self, mul_zero, zero_smul]
  · intro j hj
    have hab : f a - f b ≠ 0 := sub_ne_zero.mpr ht
    rw [act, hj, inv_mul_cancel₀ hab, one_smul]

/-- Finite interpolation realizes the exact integral weight projector as an action
of the specialized algebra. No choice of eigenvalue logarithms is needed. -/
theorem projector (a : ι → ℤ) : ∃ r, X.obj.ρ r = X.p.proj a := by
  have aux (s : Finset X.Index) : ∃ r,
      (∀ j, X.p.degree j = a → X.obj.ρ r (X.p.basis j) = X.p.basis j) ∧
      ∀ j ∈ s, X.p.degree j ≠ a → X.obj.ρ r (X.p.basis j) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert l s _ ih =>
      obtain ⟨r,hr,hr'⟩ := ih
      by_cases hl : X.p.degree l = a
      · refine ⟨r, hr, fun j hj e => hr' j ?_ e⟩
        exact (Finset.mem_insert.mp hj).resolve_left (fun h => e (h.symm ▸ hl))
      obtain ⟨u,hu,hfix,hdiag⟩ := hx.separator a l hl
      refine ⟨r*u, fun j e => ?_, fun j hj e => ?_⟩
      · rw [map_mul, Module.End.mul_apply, hfix j e, hr j e]
      · rw [map_mul, Module.End.mul_apply]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hu, map_zero]
        obtain ⟨z,hz⟩ := hdiag j
        rw [hz, map_smul, hr' j hj e, smul_zero]
  let := X.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.obj.V)
  obtain ⟨r,hr,hr'⟩ := aux Finset.univ
  refine ⟨r, X.p.basis.ext fun j => ?_⟩
  rw [WeightBasis.proj_basis]
  split
  next e => exact hr j e
  next e => exact hr' j (Finset.mem_univ j) e

end WeightModule.HasIntegralWeights
end CatLib.QuantumGroup.Lusztig
