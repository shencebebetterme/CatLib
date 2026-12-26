/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.CategoryTheory.Semisimple.SimpleEmbedding
public import CatLib.LinearAlgebra.IntegralGramSpectrum
public import CatLib.Modular.SplitFamily
public import CatLib.TensorCategory.SquaredNorm
public import CatLib.TensorCategory.TwoSidedDual.Turn

@[expose] public section
open CatLib.TensorCategory (globalDim)
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # The global dimension is an eigenvalue of a positive definite integer matrix -/

open CategoryTheory MonoidalCategory ExactPairing Module

namespace CatLib.FusionCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

include k

open scoped Matrix in
variable (C) in
/-- In characteristic zero there are integer matrices `n i`, indexed by the simple classes, with
the row of the unit class invertible, and a vector without zero entries which is an eigenvector
of each of them and of its transpose, for the same eigenvalue, namely its own entry; the sum of
the squares of the entries is the global dimension. -/
theorem exists_integer_fusion_eigenvector [CharZero k] [Fintype (SimpleClass C)] :
    ∃ (n : SimpleClass C → SimpleClass C → SimpleClass C → ℤ) (d : SimpleClass C → k)
      (i₀ : SimpleClass C),
      (∀ j, d j ≠ 0) ∧ globalDim k C = ∑ i, d i * d i ∧
      (∀ i j, d i * d j = ∑ l, (n i j l : k) * d l) ∧
      (∀ i l, d i * d l = ∑ j, (n i j l : k) * d j) ∧
      (∀ j l, j ≠ l → n i₀ j l = 0) ∧ ∀ j, n i₀ j j ≠ 0 := by
  classical
  have : HasSchurDecomposition C := IsMultifusionCategory.schur k
  have := RingCategory.simpleUnit k (C := C)
  have hsplit := isSplittingFamily_simpleRep k (C := C)
  choose ψ hb using fun s : SimpleClass C => FusionCenter.exists_balanced_simple k s.rep
  have hψ := fun s => (hb s).trace_eq
  let _P : ∀ s : SimpleClass C, ExactPairing (s.repᘁ : C) s.rep :=
    fun s => exactPairingCongrRight (show s.rep ≅ (s.repᘁ)ᘁ from ψ s)
  have hsimple : ∀ s : SimpleClass C, Simple (s.repᘁ : C) :=
    fun s => simple_rightDual k s.rep
  have hloop : ∀ s : SimpleClass C,
      TwoSidedDual.loopLeft (s.repᘁ : C) (𝟙 s.rep) = quantumTraceToDoubleDual (ψ s).hom := fun s => by
    simp [TwoSidedDual.loopLeft, quantumTraceToDoubleDual, leftQuantumTrace]
    rfl
  have hloop' : ∀ s : SimpleClass C,
      TwoSidedDual.loopRight (s.repᘁ : C) (𝟙 s.rep) = inverseQuantumTrace (ψ s).inv := fun s => by
    show (η_ (s.repᘁ : C) ((s.repᘁ)ᘁ) ≫ _ ◁ (ψ s).inv) ≫ _ ◁ 𝟙 s.rep ≫ ε_ _ _ = _
    simp [inverseQuantumTrace]
  have hbal : ∀ s : SimpleClass C, TwoSidedDual.IsBalanced s.rep (s.repᘁ : C) := fun s =>
    TwoSidedDual.isBalanced_of_hasScalarEnd k (by rw [hloop, hloop', hψ])
  have hswap : ∀ s : SimpleClass C,
      TwoSidedDual.loopLeft s.rep (𝟙 (s.repᘁ : C)) =
        TwoSidedDual.loopLeft (s.repᘁ : C) (𝟙 s.rep) := fun s => by
    rw [hbal s (𝟙 _)]
    simp [TwoSidedDual.loopLeft, TwoSidedDual.loopRight]
  have hbal' : ∀ s : SimpleClass C, TwoSidedDual.IsBalanced (s.repᘁ : C) s.rep := fun s => by
    have := hsimple s
    refine TwoSidedDual.isBalanced_of_hasScalarEnd k ?_
    rw [hswap]
    simp [TwoSidedDual.loopLeft, TwoSidedDual.loopRight]
  let d : SimpleClass C → k := fun s => TwoSidedDual.loopScalar k (s.repᘁ : C) (𝟙 s.rep)
  have hd : ∀ s, d s ≠ 0 := fun s h =>
    FusionCenter.simple_leftQuantumTrace_ne_zero k s.rep (ψ s)
      (End.ext ((HasScalarEnd.endScalar_eq_iff.1 (show endScalar k (quantumTraceToDoubleDual (ψ s).hom) = 0 by
        rw [← hloop]; exact h)).trans (zero_smul k _)))
  have hdim : globalDim k C = ∑ i, d i * d i := by
    rw [globalDim_eq_sum_squaredNorm]
    refine Finset.sum_congr (by ext; simp) fun s _ => ?_
    rw [squaredNorm_eq k s.rep (ψ s), squaredNormOfIso, ← quantumTraceToDoubleDual, ← hψ s, ← hloop]
    rfl
  let T : ∀ i j l : SimpleClass C, (l.rep ⟶ i.rep ⊗ j.rep) →ₗ[k] (l.rep ⟶ i.rep ⊗ j.rep) :=
    fun i j l =>
      TwoSidedDual.turnHom k (l.repᘁ : C) ((j.repᘁ : C) ⊗ (i.repᘁ : C))
  have hinv : ∀ i j l f, T i j l (T i j l f) = f := fun i j l f =>
    TwoSidedDual.turn_turn k (hbal l) ((hbal i).tensor (hbal j)) (hd l)
      (fun h hh => by
        by_contra hne
        have := mono_of_nonzero_from_simple hne
        obtain ⟨r, hr⟩ := HasSimpleBiproducts.exists_retraction_of_simple h
        exact id_nonzero l.rep (hr ▸ hh r)) f
  have hint : ∀ i j l, ∃ z : ℤ, LinearMap.trace k (l.rep ⟶ i.rep ⊗ j.rep) (T i j l) = z ∧
      (finrank k (l.rep ⟶ i.rep ⊗ j.rep) = 1 → z ≠ 0) := fun i j l => by
    obtain ⟨r, hr⟩ := exists_trace_eq_of_involutive (T i j l) (hinv i j l)
    exact ⟨_, hr, fun h => by rw [h]; omega⟩
  choose n hn hn1 using hint
  have hdec : ∀ U : C, ∃ (π : ∀ s : SimpleClass C, Fin (finrank k (s.rep ⟶ U)) → (U ⟶ s.rep))
      (ι' : ∀ s : SimpleClass C, Fin (finrank k (s.rep ⟶ U)) → (s.rep ⟶ U)),
      ∑ s, ∑ a, π s a ≫ ι' s a = 𝟙 U := fun U => by
    obtain ⟨π, ι', htot, -⟩ :=
      hsplit.exists_total U Finset.univ fun s hs => absurd (Finset.mem_univ s) hs
    refine ⟨fun s a => π ⟨⟨s, Finset.mem_univ s⟩, a⟩, fun s a => ι' ⟨⟨s, Finset.mem_univ s⟩, a⟩, ?_⟩
    rw [← htot, Fintype.sum_sigma, ← Finset.sum_coe_sort Finset.univ]
  obtain ⟨e⟩ := SimpleClass.rep_iso (𝟙_ C)
  let i₀ := SimpleClass.of (𝟙_ C)
  let E : ∀ j l : SimpleClass C, (l.rep ⟶ i₀.rep ⊗ j.rep) ≃ₗ[k] (l.rep ⟶ j.rep) :=
    fun j l => Linear.homCongr k (Iso.refl _) (whiskerRightIso e j.rep ≪≫ λ_ j.rep)
  refine ⟨n, d, i₀, hd, hdim, fun i j => ?_, fun i l => ?_, fun j l hjl => ?_, fun j => ?_⟩
  · obtain ⟨π, ι', htot⟩ := hdec (i.rep ⊗ j.rep)
    have := TwoSidedDual.loopScalar_id_eq_sum_into (U' := (j.repᘁ : C) ⊗ (i.repᘁ : C)) k
      (fun s : SimpleClass C => s.rep) (fun s => (s.repᘁ : C)) hsplit.eq_zero π ι' htot
    rw [TwoSidedDual.loopScalar_tensor_id] at this
    rw [this]
    exact Finset.sum_congr rfl fun s _ => by rw [← hn i j s]
  · obtain ⟨π, ι', htot⟩ := hdec ((i.repᘁ : C) ⊗ l.rep)
    have := TwoSidedDual.loopScalar_id_eq_sum_out (U' := (l.repᘁ : C) ⊗ i.rep) k
      ((hbal' i).tensor (hbal l))
      (fun s : SimpleClass C => s.rep) (fun s => (s.repᘁ : C)) hbal hsplit.eq_zero π ι' htot
    rw [TwoSidedDual.loopScalar_tensor_id] at this
    have hi : TwoSidedDual.loopScalar k i.rep (𝟙 (i.repᘁ : C)) = d i :=
      congrArg (endScalar k) (hswap i)
    rw [hi] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hn i j l]
    congr 1
    let Φ : (l.rep ⟶ i.rep ⊗ j.rep) ≃ₗ[k] ((i.repᘁ : C) ⊗ l.rep ⟶ j.rep) :=
      { (tensorLeftHomEquiv l.rep i.rep (i.repᘁ : C) j.rep).symm with
        map_add' := fun f g => by simp [tensorLeftHomEquiv]
        map_smul' := fun c f => by simp [tensorLeftHomEquiv] }
    have hconj : TwoSidedDual.turnHom k ((l.repᘁ : C) ⊗ i.rep) (j.repᘁ : C) =
        Φ.conj (T i j l) := by
      refine LinearMap.ext fun f => ?_
      obtain ⟨g, rfl⟩ := Φ.surjective f
      rw [LinearEquiv.conj_apply_apply, Φ.symm_apply_apply]
      exact (TwoSidedDual.bendLeft_turn g).symm
    rw [hconj, LinearMap.trace_conj']
  · have : Subsingleton (l.rep ⟶ i₀.rep ⊗ j.rep) := ⟨fun f g => (E j l).injective <| by
      rw [hsplit.eq_zero l j hjl.symm (E j l f), hsplit.eq_zero l j hjl.symm (E j l g)]⟩
    have h0 : T i₀ j l = 0 := LinearMap.ext fun f => Subsingleton.elim _ _
    have := hn i₀ j l
    rw [h0, map_zero, eq_comm, Int.cast_eq_zero] at this
    exact this
  · refine hn1 i₀ j j ?_
    rw [(E j j).finrank_eq]
    exact hsplit.finrank_end_eq_one j

open scoped Matrix in
variable (C) in
/-- The global dimension is an eigenvalue of `Nᵀ * N` for an integer matrix `N` that is injective
over the complex numbers. -/
theorem exists_integer_gram_eigenvector [CharZero k] [Fintype (SimpleClass C)] :
    ∃ (N : Matrix (SimpleClass C × SimpleClass C) (SimpleClass C) ℤ) (d : SimpleClass C → k),
      d ≠ 0 ∧ Function.Injective (N.map (Int.castRingHom ℂ)).mulVec ∧
        (Nᵀ * N).map (Int.castRingHom k) *ᵥ d = globalDim k C • d := by
  classical
  obtain ⟨n, d, i₀, hd, hdim, h₁, h₂, hoff, hdiag⟩ := exists_integer_fusion_eigenvector k C
  refine ⟨Matrix.of fun il j => n il.1 j il.2, d, fun h => hd i₀ (congrFun h i₀),
    fun v w hvw => funext fun j => ?_, ?_⟩
  · have h := congrFun hvw (i₀, j)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, eq_intCast] at h
    rw [Finset.sum_eq_single j (fun m _ hm => by rw [hoff m j hm, Int.cast_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h),
      Finset.sum_eq_single j (fun m _ hm => by rw [hoff m j hm, Int.cast_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ j) h)] at h
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (hdiag j)) h
  · rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Matrix.of_apply, eq_intCast, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    calc ∑ i, ∑ l, (n i j l : k) * ∑ m, (n i m l : k) * d m
        = ∑ i, d i * ∑ l, (n i j l : k) * d l := by
          simp only [← h₂, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      _ = globalDim k C * d j := by
          rw [hdim, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [← h₁, mul_assoc]

/-- The global dimension is totally positive. -/
theorem isTotallyPositive_globalDim [CharZero k] : IsTotallyPositiveAlgebraic (globalDim k C) := by
  classical
  have : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨N, d, hd, hinj, hN⟩ := exists_integer_gram_eigenvector k C
  exact (integralGram_totallyPositive_of_injective N hinj hd hN).1

/-- The global dimension is not zero. -/
theorem globalDim_ne_zero_of_charZero [CharZero k] : globalDim k C ≠ 0 :=
  (isTotallyPositive_globalDim k (C := C)).ne_zero

end CatLib.FusionCategory
