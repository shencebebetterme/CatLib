/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:27:00 +08:00
-/
module

public import CatLib.FusionRing.MatrixCoefficientDescent
public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The action algebra and its trace pairing

For an irreducible ring action over an algebraically closed field,
Jacobson density identifies the span of the action with the full
endomorphism algebra. The action matrices then separate points via
the trace pairing. Neither statement needs semisimplicity of the ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {A : Type*} [Ring A] {L : Type*} [Field L]
    {V : Type*} [AddCommGroup V] [Module L V] (ρ : A →+* End L V)

/-- Scalar span of a unital ring action. -/
abbrev algebra (K : Type*) [Field K] [Algebra K L] [Module K V] [IsScalarTower K L V] : Subalgebra K (End L V) :=
  Algebra.adjoin K (Set.range ρ)

theorem algebra_eq_span (K : Type*) [Field K] [Algebra K L] [Module K V] [IsScalarTower K L V] :
    (algebra ρ K).toSubmodule = Submodule.span K (Set.range ρ) := by
  let S : Submonoid (End L V) :=
    { carrier := Set.range ρ
      one_mem' := ⟨1,map_one ρ⟩
      mul_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a*b,map_mul ρ _ _⟩ }
  rw [algebra,Algebra.adjoin_eq_span]
  change Submodule.span K (Submonoid.closure (S : Set (End L V)) : Set (End L V)) = _
  rw [S.closure_eq]
  rfl

theorem action_mem (K : Type*) [Field K] [Algebra K L] [Module K V] [IsScalarTower K L V] (a : A) : ρ a ∈ algebra ρ K :=
  Algebra.subset_adjoin ⟨a,rfl⟩

variable [FiniteDimensional L V] [Nontrivial V] [IsAlgClosed L]
    (irr : ∀ W : Submodule L V, (∀ a : A, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)

include irr in
theorem dense : ⊤ ≤ Submodule.span L (Set.range ρ) := by
  let B := algebra ρ L
  let : IsSimpleModule B V := by
    rw [isSimpleModule_iff]
    refine { exists_pair_ne := ⟨⊥,⊤,bot_ne_top⟩, eq_bot_or_eq_top := ?_ }
    intro W
    rcases irr (W.restrictScalars L)
      (fun a v h => W.smul_mem (⟨ρ a,action_mem ρ L a⟩ : B) h) with e|e
    · left
      exact bot_unique (fun v hv => show v ∈ (⊥ : Submodule L V) from e.le hv)
    · right
      exact top_unique (fun v _ => show v ∈ W.restrictScalars L from e.ge (Submodule.mem_top))
  intro f _
  let f' : End (End B V) V :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by
        intro a v
        obtain ⟨c,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed L).2 a
        exact map_smul f c v }
  have := Module.Finite.of_restrictScalars_finite L (End B V) V
  obtain ⟨b,hb⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective f'
  have ef : b.val = f := LinearMap.ext fun v => LinearMap.congr_fun hb v
  rw [← ef,← algebra_eq_span]
  exact b.property

include irr in
theorem trace_separates {x y : End L V}
    (h : ∀ a, LinearMap.trace L V (x * ρ a) = LinearMap.trace L V (y * ρ a)) : x = y := by
  have z (u : End L V) : LinearMap.trace L V ((x-y)*u) = 0 := by
    have hu := dense ρ irr (show u ∈ (⊤ : Submodule L (End L V)) from trivial)
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a,rfl⟩ := hv
      rw [sub_mul,map_sub,h,sub_self]
    | zero => simp
    | add _ _ _ _ i j => rw [mul_add,map_add,i,j,add_zero]
    | smul c _ _ i => rw [mul_smul_comm,map_smul,i,smul_zero]
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro v
  change (x-y) v = 0
  by_contra ne
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one L ne
  have eq : (x-y) * φ.smulRight v = φ.smulRight ((x-y) v) := by ext; simp
  have c := z (φ.smulRight v)
  rw [eq,LinearMap.trace_smulRight,e] at c
  exact one_ne_zero c

end CatLib.ActionSpan
