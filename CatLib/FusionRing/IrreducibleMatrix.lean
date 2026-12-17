/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:57:22 +08:00
-/
module

public import CatLib.FusionRing.TraceConjugacy
public import CatLib.FusionRing.CyclotomicTraceTransfer

/-! # Irreducibility and scalar extension for matrices

An invariant subspace extends to the span of its coordinatewise image.
A linear retraction of the field extension shows that the original
subspace can be recovered from this span.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type*} [Ring A] {F L : Type*} [Field F] [Field L]
    {I : Type*} [Fintype I] [DecidableEq I] (M : A →+* Matrix I I F)

/-- A matrix representation acts on column vectors. -/
abbrev matrixAction : A →+* End F (I → F) :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp M

theorem irreducible_of_map (f : F →+* L)
    (irr : ∀ U : Submodule L (I → L),
      (∀ a : A, ∀ v ∈ U, matrixAction (f.mapMatrix.comp M) a v ∈ U) → U = ⊥ ∨ U = ⊤)
    (U : Submodule F (I → F)) (stable : ∀ a : A, ∀ v ∈ U, matrixAction M a v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  let image (v : I → F) := f ∘ v
  let W := Submodule.span L (image '' (U : Set (I → F)))
  have mem {v : I → F} (h : v ∈ U) : image v ∈ W := Submodule.subset_span ⟨v,h,rfl⟩
  have closed (a : A) (w : I → L) (hw : w ∈ W) :
      matrixAction (f.mapMatrix.comp M) a w ∈ W := by
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨v,hv,rfl⟩ := h
      have e : matrixAction (f.mapMatrix.comp M) a (image v) = image (matrixAction M a v) :=
        funext fun i => (RingHom.map_mulVec f (M a) v i).symm
      rw [e]
      exact mem (stable a v hv)
    | zero => rw [map_zero]; exact W.zero_mem
    | add _ _ _ _ i j => rw [map_add]; exact W.add_mem i j
    | smul c _ _ i => rw [map_smul]; exact W.smul_mem c i
  rcases irr W closed with bot|top
  · left
    apply bot_unique
    intro v hv
    have eq : image v = 0 := bot.le (mem hv)
    exact show v = 0 from funext fun i => f.injective
      ((congrFun eq i).trans (map_zero f).symm)
  · right
    let := f.toAlgebra
    obtain ⟨p,hp⟩ := (Algebra.linearMap F L).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr f.injective)
    have fix (x : F) : p (f x) = x := LinearMap.congr_fun hp x
    have project (w : I → L) (hw : w ∈ W) (c : L) : (fun i => p (c * w i)) ∈ U := by
      induction hw using Submodule.span_induction generalizing c with
      | mem w h =>
        obtain ⟨v,hv,rfl⟩ := h
        have e : (fun i => p (c * image v i)) = p c • v := by
          funext i
          rw [mul_comm,Pi.smul_apply,smul_eq_mul,mul_comm (p c)]
          exact map_smul p (v i) c
        rw [e]
        exact U.smul_mem _ hv
      | zero => simp only [Pi.zero_apply,mul_zero,map_zero]; exact U.zero_mem
      | add w z _ _ i j =>
        simp only [Pi.add_apply,mul_add,map_add]
        exact U.add_mem (i c) (j c)
      | smul d w _ i =>
        simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using i (c*d)
    apply top_unique
    intro v _
    simpa only [one_mul,image,Function.comp_apply,fix] using
      project (image v) (top.ge Submodule.mem_top) 1

variable {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [Nontrivial V] [IsAlgClosed L] [CharZero L] (ρ : A →+* End L V)
    (irr : ∀ U : Submodule L V, (∀ a : A, ∀ v ∈ U, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤)

include irr in
/-- An irreducible representation of a ring with a finite integral basis
admits an irreducible matrix model over any algebraic closure of ℚ.
The embedding into the coefficient field preserves the full character. -/
theorem algebraic_matrix {J : Type*} [Fintype J] (b : Basis J ℤ A)
    (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] :
    ∃ n : ℕ, 0 < n ∧ ∃ (N : A →+* Matrix (Fin n) (Fin n) Ω) (f : Ω →+* L),
      (∀ a, f (N a).trace = LinearMap.trace L V (ρ a)) ∧
      (∀ U : Submodule Ω (Fin n → Ω),
        (∀ a : A, ∀ v ∈ U, matrixAction N a v ∈ U) → U = ⊥ ∨ U = ⊤) := by
  let K := algebraicClosure ℚ L
  let e := IsAlgClosure.equiv ℚ K Ω
  let g := e.toRingEquiv.toRingHom
  let f : Ω →+* L := K.val.toRingHom.comp e.symm.toRingEquiv.toRingHom
  obtain ⟨n,P,hP⟩ := exists_algebraic_trace_model b ρ
  let N := g.mapMatrix.comp P
  have tr (a : A) : f (N a).trace = LinearMap.trace L V (ρ a) := by
    change f ((P a).map g).trace = _
    rw [← AddMonoidHom.map_trace]
    exact (congrArg K.val (e.symm_apply_apply (P a).trace)).trans (hP a)
  let σ := matrixAction (f.mapMatrix.comp N)
  have ht (a : A) : LinearMap.trace L V (ρ a) = LinearMap.trace L _ (σ a) := by
    change _ = LinearMap.trace L _ ((N a).map f).toLin'
    rw [Matrix.trace_toLin'_eq, ← AddMonoidHom.map_trace]
    exact (tr a).symm
  have hdim := finrank_eq_of_trace ρ σ ht
  rw [finrank_pi,Fintype.card_fin] at hdim
  exact ⟨n, hdim ▸ finrank_pos, N, f, tr,
    irreducible_of_map N f (irreducible_of_trace ρ σ irr ht)⟩

end CatLib.ActionSpan
