/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.Discriminant
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! # Free rank and torsion of a symmetric integral presentation

Split the radical by extending an integral basis, then identify the finite
part with the discriminant group and compute the pairing on every pair
of elements in those coordinates.
-/

@[expose] public section
noncomputable section
namespace Matrix

open Finset
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A symmetric integer matrix is congruent to a non-singular one and zero. -/
theorem exists_congruent_fromBlocks_zero {A : Matrix n n ℤ} (hA : A.IsSymm) :
    ∃ (r k : ℕ) (B : Matrix (Fin r) (Fin r) ℤ), B.IsSymm ∧ B.det ≠ 0 ∧
      Congruent A (fromBlocks B 0 0 (0 : Matrix (Fin k) (Fin k) ℤ)) := by
  classical
  let N := LinearMap.ker A.mulVecLin
  obtain ⟨k, bN⟩ := Submodule.basisOfPid (Pi.basisFun ℤ n) N
  obtain ⟨r, bR⟩ := Submodule.basisOfPid (Pi.basisFun ℤ n) (LinearMap.range A.mulVecLin)
  have hlift : ∀ i, ∃ c, A *ᵥ c = (bR i : n → ℤ) := fun i => mem_range_mulVecLin.1 (bR i).2
  choose c hc using hlift
  let v : Fin r ⊕ Fin k → n → ℤ := Sum.elim c fun j => (bN j : n → ℤ)
  have hAv : ∀ x : Fin r → ℤ, A *ᵥ (∑ i, x i • c i) = ((∑ i, x i • bR i :
      LinearMap.range A.mulVecLin) : n → ℤ) := fun x => by
    simp only [Submodule.coe_sum, Submodule.coe_smul, mulVec_sum, mulVec_smul, hc]
  have hker : ∀ j, A *ᵥ (bN j : n → ℤ) = 0 := fun j => LinearMap.mem_ker.1 (bN j).2
  have hli : LinearIndependent ℤ v := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fintype.sum_sum_type] at hg
    simp only [v, Sum.elim_inl, Sum.elim_inr] at hg
    have hR : (∑ i, g (Sum.inl i) • bR i : LinearMap.range A.mulVecLin) = 0 := Subtype.ext (by
      rw [← hAv, Submodule.coe_zero]
      have h := congrArg (A *ᵥ ·) hg
      simp only [mulVec_add, mulVec_sum, mulVec_smul, hker, smul_zero, sum_const_zero, add_zero,
        mulVec_zero] at h ⊢
      exact h)
    have h1 := Fintype.linearIndependent_iff.1 bR.linearIndependent _ hR
    have hN : (∑ j, g (Sum.inr j) • bN j : N) = 0 := Subtype.ext (by simpa [h1] using hg)
    rintro (i | j)
    · exact h1 i
    · exact Fintype.linearIndependent_iff.1 bN.linearIndependent _ hN j
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨α, hα⟩ : ∃ α : Fin r → ℤ,
        A *ᵥ x = ((∑ i, α i • bR i : LinearMap.range A.mulVecLin) : n → ℤ) :=
      ⟨bR.repr ⟨A *ᵥ x, mem_range_mulVecLin.2 ⟨x, rfl⟩⟩, by rw [bR.sum_repr]⟩
    have hmem : x - ∑ i, α i • c i ∈ N := by
      simp only [N, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hAv, hα, sub_self]
    have hx : x = (∑ i, α i • c i) + ∑ j, bN.repr ⟨_, hmem⟩ j • (bN j : n → ℤ) := by
      have h : ((⟨_, hmem⟩ : N) : n → ℤ) = _ := congrArg Subtype.val (bN.sum_repr ⟨_, hmem⟩).symm
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      rw [← h, add_sub_cancel]
    rw [hx]
    exact add_mem
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  let b := Module.Basis.mk hli hsp
  let P : Matrix n (Fin r ⊕ Fin k) ℤ := (Pi.basisFun ℤ n).toMatrix b
  let Q : Matrix (Fin r ⊕ Fin k) n ℤ := b.toMatrix (Pi.basisFun ℤ n)
  have hPQ : P * Q = 1 := (Pi.basisFun ℤ n).toMatrix_mul_toMatrix_flip b
  have hQP : Q * P = 1 := b.toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ n)
  have hP : ∀ x i, P x i = v i x := fun x i => by
    simp [P, b, Module.Basis.toMatrix_apply]
  set M := Pᵀ * A * P with hM
  have hMs : M.IsSymm := by
    rw [hM, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hcol : ∀ i j, M i (Sum.inr j) = 0 := by
    intro i j
    have h0 : ∀ x, (A * P) x (Sum.inr j) = 0 := fun x => by
      have h := congrFun (hker j) x
      simpa [Matrix.mul_apply, mulVec, dotProduct, hP, v] using h
    rw [hM, Matrix.mul_assoc, Matrix.mul_apply]
    simp [h0]
  have hblocks : M = fromBlocks M.toBlocks₁₁ 0 0 (0 : Matrix (Fin k) (Fin k) ℤ) := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · simpa using hcol (Sum.inl i) j
    · simpa [hMs.apply] using hcol (Sum.inl j) i
    · simpa using hcol (Sum.inr i) j
  refine ⟨r, k, M.toBlocks₁₁, ?_, ?_, ⟨P, Q, hPQ, hQP, hM ▸ hblocks⟩⟩
  · ext i j
    exact hMs.apply (Sum.inl i) (Sum.inl j)
  · intro hdet
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    set y : Fin r ⊕ Fin k → ℤ := Sum.elim w 0
    have hMy : M *ᵥ y = 0 := by
      rw [hblocks, fromBlocks_mulVec]
      simp [y, hw0]
    have hAy : A *ᵥ (P *ᵥ y) = 0 := by
      have h := congrArg (Qᵀ *ᵥ ·) hMy
      simp only [mulVec_zero, hM, mulVec_mulVec, ← Matrix.mul_assoc, ← transpose_mul, hPQ,
        transpose_one, Matrix.one_mul] at h
      rwa [mulVec_mulVec]
    have hPy : P *ᵥ y = ∑ i, w i • c i := by
      ext x
      simp [mulVec, dotProduct, Fintype.sum_sum_type, hP, v, y, Finset.sum_apply, mul_comm]
    rw [hPy, hAv] at hAy
    exact hw (funext (Fintype.linearIndependent_iff.1 bR.linearIndependent w
      (Subtype.ext hAy)))

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] {A : Matrix ι ι ℤ}
  {φ : (ι → ℤ) →+ G}

/-- The columns of `A` present the additive group `H` on the given generators. -/
structure Presents (A : Matrix ι ι ℤ) (φ : (ι → ℤ) →+ G) : Prop where
  surjective : Function.Surjective φ
  ker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x

omit [DecidableEq ι] in
/-- The cokernel gives a canonical choice of group presented by the matrix. -/
theorem presents_integralCokernel (A : Matrix ι ι ℤ) :
    A.Presents (LinearMap.range A.mulVecLin).mkQ.toAddMonoidHom :=
  ⟨Submodule.mkQ_surjective _, fun _ => (Submodule.Quotient.mk_eq_zero _).trans
    mem_range_mulVecLin⟩

/-- The first isomorphism theorem for the generators of the presentation. -/
def Presents.cokernelEquiv (h : A.Presents φ) : A.integralCokernel ≃ₗ[ℤ] G :=
  let f := φ.toIntLinearMap
  have eq : LinearMap.range A.mulVecLin = LinearMap.ker f := by
    ext x
    rw [mem_range_mulVecLin, LinearMap.mem_ker]
    exact (h.ker x).symm
  (Submodule.quotEquivOfEq _ _ eq).trans (f.quotKerEquivOfSurjective h.surjective)

/-- An integral presentation has finite cokernel precisely when the matrix
is nonsingular. -/
theorem Presents.det_ne_zero_iff_finite (h : A.Presents φ) : A.det ≠ 0 ↔ Finite G := by
  constructor
  · exact fun hd => @Finite.of_surjective _ _ (finite_integralCokernel hd)
      h.cokernelEquiv h.cokernelEquiv.surjective
  · intro hG
    have hc : ((Nat.card G : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hmem : ∀ j, ∃ u, A *ᵥ u = ((Nat.card G : ℕ) : ℤ) • (Pi.single j 1 : ι → ℤ) := fun j => by
      rw [← h.ker, map_zsmul, natCast_zsmul]
      exact card_nsmul_eq_zero'
    choose W hW using hmem
    have h : A * (of fun i j => W j i) =
        ((Nat.card G : ℕ) : ℤ) • (1 : Matrix ι ι ℤ) := by
      ext i j
      rw [mul_apply, smul_apply, one_apply, smul_eq_mul]
      have := congrFun (hW j) i
      rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply] at this
      exact this
    intro h0
    have h' := congrArg det h
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h'
    exact pow_ne_zero _ hc h'.symm

/-- With the convention that infinite groups have cardinality zero in `ℕ`,
the determinant formula includes singular presentations. -/
theorem Presents.natCard (h : A.Presents φ) : Nat.card G = A.det.natAbs := by
  by_cases hd : A.det = 0
  · have : Infinite G := not_finite_iff_infinite.mp (mt h.det_ne_zero_iff_finite.mpr (not_not.mpr hd))
    rw [Nat.card_eq_zero_of_infinite, hd, Int.natAbs_zero]
  · exact (Nat.card_congr h.cokernelEquiv.symm.toEquiv).trans (natCard_integralCokernel hd)

/-- The torsion of a group presented by a matrix congruent to `B ⊕ 0` is the cokernel of `B`, with
the form of `B⁻¹` on witnesses, and the rank is the number of zero rows. -/
theorem Presents.exists_torsion_equiv (h : A.Presents φ) {r k : ℕ} {B : Matrix (Fin r) (Fin r) ℤ}
    (hB0 : B.det ≠ 0)
    (hc : Congruent A (fromBlocks B 0 0 (0 : Matrix (Fin k) (Fin k) ℤ))) :
    Module.finrank ℤ G = k ∧
      ∃ e : integralCokernel B ≃+ AddCommGroup.torsion G, ∀ y z : Fin r → ℤ,
        ∃ x u w : ι → ℤ, φ x = e (Submodule.Quotient.mk y) ∧
          φ u = e (Submodule.Quotient.mk z) ∧ A *ᵥ w = B.det • u ∧
          ((x ⬝ᵥ w : ℤ) : ℚ) / B.det = dualPairing B y z := by
  classical
  obtain ⟨hφ, hker⟩ := h
  obtain ⟨P, Q, hPQ, hQP, hD⟩ := hc
  set D : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ := fromBlocks B 0 0 0 with hDdef
  have hAQ : A = Qᵀ * D * Q := by
    calc A = (P * Q)ᵀ * A * (P * Q) := by simp [hPQ]
      _ = Qᵀ * (Pᵀ * A * P) * Q := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * D * Q := by rw [hD]
  have hQt : Pᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQP, transpose_one]
  have hPt : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  have hAP : ∀ v : Fin r ⊕ Fin k → ℤ, A *ᵥ (P *ᵥ v) = Qᵀ *ᵥ (D *ᵥ v) := fun v => by
    rw [hAQ, mulVec_mulVec, Matrix.mul_assoc, hQP, Matrix.mul_one, mulVec_mulVec]
  let ψ : (Fin r ⊕ Fin k → ℤ) →ₗ[ℤ] G :=
    (φ.comp Qᵀ.mulVecLin.toAddMonoidHom).toIntLinearMap
  have hψ : ∀ z, ψ z = φ (Qᵀ *ᵥ z) := fun _ => rfl
  have hψsurj : Function.Surjective ψ := fun g => by
    obtain ⟨x, rfl⟩ := hφ g
    exact ⟨Pᵀ *ᵥ x, by rw [hψ, mulVec_mulVec, hPt, one_mulVec]⟩
  have hψ0 : ∀ (a : Fin r → ℤ) (b : Fin k → ℤ),
      ψ (Sum.elim a b) = 0 ↔ (∃ v, B *ᵥ v = a) ∧ b = 0 := by
    intro a b
    rw [hψ, hker]
    constructor
    · rintro ⟨u, hu⟩
      have h : D *ᵥ (Q *ᵥ u) = Sum.elim a b := by
        have h := congrArg (Pᵀ *ᵥ ·) hu
        rw [hAQ] at h
        simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hQt, Matrix.one_mul, one_mulVec] using h
      rw [hDdef, fromBlocks_mulVec] at h
      refine ⟨⟨(Q *ᵥ u) ∘ Sum.inl, funext fun i => ?_⟩, funext fun j => ?_⟩
      · simpa using congrFun h (Sum.inl i)
      · simpa using (congrFun h (Sum.inr j)).symm
    · rintro ⟨⟨v, rfl⟩, rfl⟩
      refine ⟨P *ᵥ Sum.elim v 0, ?_⟩
      rw [hAP, hDdef, fromBlocks_mulVec]
      simp
  -- the two projections
  let ψl : (Fin r → ℤ) →ₗ[ℤ] G := ψ ∘ₗ
    { toFun := fun a => Sum.elim a 0
      map_add' := fun a a' => by funext i; rcases i with i | i <;> simp
      map_smul' := fun c a => by funext i; rcases i with i | i <;> simp }
  have hψl : ∀ a, ψl a = 0 ↔ a ∈ LinearMap.range B.mulVecLin := fun a => by
    rw [mem_range_mulVecLin, show ψl a = ψ (Sum.elim a 0) from rfl, hψ0]
    simp
  let em : integralCokernel B →ₗ[ℤ] G := (LinearMap.range B.mulVecLin).liftQ ψl fun a ha =>
    LinearMap.mem_ker.2 ((hψl a).2 ha)
  have hem : ∀ a, em (Submodule.Quotient.mk a) = ψ (Sum.elim a 0) := fun _ => rfl
  have hinj : Function.Injective em := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a
    induction a using Submodule.Quotient.induction_on with | H a => ?_
    exact fun ha => (Submodule.Quotient.mk_eq_zero _).2 ((hψl a).1 ha)
  have hdet : ∀ a : Fin r → ℤ, B.det • em (Submodule.Quotient.mk a) = 0 := fun a => by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2
      (mem_range_mulVecLin.2 ⟨B.adjugate *ᵥ a, by
        rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]⟩), map_zero]
  have hrange : LinearMap.range em = Submodule.torsion ℤ G := by
    refine le_antisymm ?_ fun g hg => ?_
    · rintro _ ⟨a, rfl⟩
      induction a using Submodule.Quotient.induction_on with | H a => ?_
      exact ⟨⟨B.det, mem_nonZeroDivisors_of_ne_zero hB0⟩, hdet a⟩
    · obtain ⟨z, rfl⟩ := hψsurj g
      obtain ⟨⟨c, hc0⟩, hcz⟩ := hg
      have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
      have h0 : ψ (Sum.elim (c • (z ∘ Sum.inl)) (c • (z ∘ Sum.inr))) = 0 := by
        rw [show Sum.elim (c • (z ∘ Sum.inl)) (c • (z ∘ Sum.inr)) = c • z from
          funext fun i => by rcases i with i | i <;> rfl, map_smul]
        exact hcz
      have hb : z ∘ Sum.inr = 0 :=
        (smul_eq_zero.1 ((hψ0 _ _).1 h0).2).resolve_left (nonZeroDivisors.ne_zero hc0)
      exact ⟨Submodule.Quotient.mk (z ∘ Sum.inl), by rw [hem, ← hb, ← hz]⟩
  let e : integralCokernel B ≃+ Submodule.torsion ℤ G :=
    ((LinearEquiv.ofInjective em hinj).trans (LinearEquiv.ofEq _ _ hrange)).toAddEquiv
  let e' : integralCokernel B ≃+ AddCommGroup.torsion G :=
    e.trans (AddEquiv.addSubgroupCongr Submodule.torsion_int)
  refine ⟨?_, e', fun y z => ?_⟩
  · -- the rank
    let pr : (Fin r ⊕ Fin k → ℤ) →ₗ[ℤ] (Fin k → ℤ) := LinearMap.funLeft ℤ ℤ Sum.inr
    have hle : LinearMap.ker ψ ≤ LinearMap.ker pr := fun z hz => by
      rw [LinearMap.mem_ker, ← Sum.elim_comp_inl_inr z, hψ0] at hz
      exact LinearMap.mem_ker.2 hz.2
    let π : G →ₗ[ℤ] (Fin k → ℤ) :=
      ((LinearMap.ker ψ).liftQ pr hle) ∘ₗ (ψ.quotKerEquivOfSurjective hψsurj).symm.toLinearMap
    have hπ : ∀ z, π (ψ z) = z ∘ Sum.inr := fun z => by
      show (LinearMap.ker ψ).liftQ pr hle ((ψ.quotKerEquivOfSurjective hψsurj).symm (ψ z)) = _
      rw [show ψ z = ψ.quotKerEquivOfSurjective hψsurj (Submodule.Quotient.mk z) from rfl,
        LinearEquiv.symm_apply_apply]
      rfl
    have hπsurj : Function.Surjective π := fun b => ⟨ψ (Sum.elim 0 b), by rw [hπ]; rfl⟩
    have hπker : LinearMap.ker π = Submodule.torsion ℤ G := by
      rw [← hrange]
      refine le_antisymm (fun g hg => ?_) ?_
      · obtain ⟨z, rfl⟩ := hψsurj g
        rw [LinearMap.mem_ker, hπ] at hg
        exact ⟨Submodule.Quotient.mk (z ∘ Sum.inl), by rw [hem, ← hg, Sum.elim_comp_inl_inr]⟩
      · rintro _ ⟨a, rfl⟩
        induction a using Submodule.Quotient.induction_on with | H a => ?_
        rw [hem, LinearMap.mem_ker, hπ]
        rfl
    have : Module.Finite ℤ G := Module.Finite.of_surjective ψ hψsurj
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker π)
    rw [(π.quotKerEquivOfSurjective hπsurj).finrank_eq, Module.finrank_fin_fun, hπker,
      Module.finrank_eq_zero_iff_isTorsion.2 Submodule.torsion_isTorsion, add_zero] at h
    exact h.symm
  · refine ⟨Qᵀ *ᵥ Sum.elim y 0, Qᵀ *ᵥ Sum.elim z 0,
      P *ᵥ Sum.elim (B.adjugate *ᵥ z) 0, rfl, rfl, ?_, ?_⟩
    · rw [hAP, hDdef, fromBlocks_mulVec, ← mulVec_smul]
      congr 1
      funext i
      rcases i with i | i <;> simp [mulVec_mulVec, mul_adjugate]
    · rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hQP, one_mulVec,
        sumElim_dotProduct_sumElim, zero_dotProduct, add_zero,
        ← dualPairing_mulVec_right hB0, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
        dualPairing_smul_right, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hB0)]

end Matrix
