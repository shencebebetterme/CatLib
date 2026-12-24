/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:42:44 +08:00
-/
module

public import CatLib.FusionRing.Codegree.Extension
public import CatLib.FusionRing.IrreducibleExtension
public import CatLib.NumberTheory.DNumberField

/-! # Transporting the d-number theorem for a based ring

The traces of an irreducible representation are realized by algebraic
matrices. The same matrices give an irreducible complex representation.
Transport the scalar by the two embeddings of the algebraic numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open Module ActionSpan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
    {F L V W : Type*} [Field F] [Field L] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module L W]

/-- The character formula for the formal codegree with coefficients in
an arbitrary field. In characteristic zero the denominator is nonzero
for every nonzero finite-dimensional representation. -/
def formalOver (ρ : A →+* End F V) : F :=
  (∑ i, LinearMap.trace F V (ρ (B.basis (B.dual i))) *
    LinearMap.trace F V (ρ (B.basis i))) / (finrank F V : F)

theorem formalOver_map [FiniteDimensional F V] [FiniteDimensional L W]
    (ρ : A →+* End F V) (σ : A →+* End L W) (f : F →+* L)
    (tr : ∀ a, f (LinearMap.trace F V (ρ a)) = LinearMap.trace L W (σ a)) :
    f (formalOver B ρ) = formalOver B σ := by
  have d := tr 1
  rw [map_one ρ, map_one σ, LinearMap.trace_one, LinearMap.trace_one] at d
  simp only [formalOver, map_div₀, map_sum, map_mul, tr, d]

theorem irreducible_on_basis (ρ : A →+* End F V)
    (irr : ∀ U : Submodule F V, (∀ a, ∀ v ∈ U, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤)
    (U : Submodule F V) (h : ∀ i, ∀ v ∈ U, ρ (B.basis i) v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  apply irr
  intro a v hv
  rw [← B.basis.sum_repr a, map_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul, LinearMap.smul_apply]
  exact U.toAddSubgroup.zsmul_mem (h i v hv) _

variable [CharZero L] [IsAlgClosed L] [FiniteDimensional L W] [Nontrivial W]

/-- The complex d-number theorem for the same based ring suffices over
every algebraically closed field of characteristic zero. -/
theorem formalOver_isDNumberIn
    (hc : ∀ (n : ℕ) [NeZero n] (σ : A →+* End ℂ (Fin n → ℂ)),
      (∀ U : Submodule ℂ (Fin n → ℂ),
        (∀ i, ∀ v ∈ U, σ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤) →
      IsDNumber (formal B σ))
    (ρ : A →+* End L W)
    (irr : ∀ U : Submodule L W, (∀ i, ∀ v ∈ U, ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤) :
    IsDNumberIn (formalOver B ρ) := by
  let K := algebraicClosure ℚ ℂ
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨n, hn, M, f, tr, irrM⟩ := algebraic_matrix ρ (fun U h =>
    irr U fun i => h (B.basis i)) B.basis K
  have : NeZero n := ⟨hn.ne'⟩
  let g := K.val.toRingHom
  let σ := matrixAction (g.mapMatrix.comp M)
  have sc := hc n σ (irreducible_on_basis B σ (irreducible_map M g irrM))
  have eq : f (formalOver B (matrixAction M)) = formalOver B ρ := by
    refine formalOver_map B _ _ f fun a => ?_
    change f (LinearMap.trace K _ (M a).toLin') = _
    rw [Matrix.trace_toLin'_eq, tr]
  rw [← eq]
  apply IsDNumber.map_algebraicNumbers
  have c : g (formalOver B (matrixAction M)) = formal B σ := by
    refine formalOver_map B _ σ g fun a => ?_
    change g (LinearMap.trace K _ (M a).toLin') = LinearMap.trace ℂ _ ((M a).map g).toLin'
    rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, ← AddMonoidHom.map_trace]
  rw [← c] at sc
  exact sc

end CatLib.Codegree
