/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:26:18 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.DiagonalNeighborhood
public import CatLib.FusionCategory.Frobenius.NormalRestriction
public import CatLib.FusionCategory.Frobenius.TensorSemisimple
public import CatLib.FusionCategory.Frobenius.SimultaneousReturns

/-! # Simultaneous eigenvectors on a finite-index subgroup
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {G F I V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
    {b : Basis I ℂ V} {τ : Representation ℂ G V}


def VirtuallyAbelian (τ : Representation ℂ G V) : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ g ∈ H, ∀ h ∈ H, Commute (τ g) (τ h)

variable [FiniteDimensional ℂ V]

theorem scalar_on_irreducible (h : τ.IsIrreducible)
    (T : End ℂ V) (c : ∀ g, Commute T (τ g)) : ∃ a : ℂ, ∀ v, T v = a • v := by
  cases subsingleton_or_nontrivial V with
  | inl _ => exact ⟨0,fun _ => Subsingleton.elim ..⟩
  | inr ne =>
    obtain ⟨a,e⟩ := End.exists_eigenvalue T
    let P : Subrepresentation τ := {
      toSubmodule := T.eigenspace a
      apply_mem_toSubmodule := by
        intro g v hv
        rw [End.mem_eigenspace_iff] at hv ⊢
        rw [← End.mul_apply,(c g).eq,End.mul_apply,hv,map_smul] }
    have top : P = ⊤ := (eq_bot_or_eq_top P).resolve_left
      (fun z => e (congrArg Subrepresentation.toSubmodule z))
    exact ⟨a,fun v => End.mem_eigenspace_iff.mp (show v ∈ P by rw [top]; trivial)⟩

theorem eigenbasis (s : τ.IsSemisimpleRepresentation) (h : ∀ g a, Commute (τ g) (τ a)) :
    ∃ (I : Type) (_ : Finite I) (b : Basis I ℂ V), ∀ g i, ∃ a : ℂ, τ g (b i) = a • b i := by
  let P : Set V := {v | ∀ g, ∃ a : ℂ, τ g v = a • v}
  have span : Submodule.span ℂ P = ⊤ := by
    apply Boundary.atoms_span s
    rintro ⟨U,m⟩ v hv
    apply Submodule.subset_span
    intro g
    have c (a) : Commute (U.toRepresentation g) (U.toRepresentation a) :=
      LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (h g a).eq x.val)
    obtain ⟨z,e⟩ := scalar_on_irreducible (Constituent.irreducible_of_atom m) _ c
    exact ⟨z,congrArg Subtype.val (e ⟨v,hv⟩)⟩
  obtain ⟨J,f,_,a,l⟩ := exists_linearIndependent' ℂ (Subtype.val : P → V)
  rw [Subtype.range_val,span] at a
  refine ⟨J,l.finite,Basis.mk l a.ge,fun g i => ?_⟩
  rw [Basis.mk_apply]
  exact (f i).property g

theorem VirtuallyAbelian.basis (h : VirtuallyAbelian τ) (s : τ.IsSemisimpleRepresentation) :
    ∃ (H : Subgroup G) (_ : H.Normal) (_ : H.FiniteIndex)
      (I : Type) (_ : Finite I) (b : Basis I ℂ V), diagonalOn H b τ := by
  obtain ⟨H,m,p⟩ := h
  obtain ⟨I,a,b,e⟩ := eigenbasis (Boundary.normal_restriction τ H.normalCore s)
    (fun g v => p g (H.normalCore_le g.property) v (H.normalCore_le v.property))
  exact ⟨H.normalCore,inferInstance,inferInstance,I,a,b,fun g hg => e ⟨g,hg⟩⟩

end CatLib.Frobenius.Growth.Torus
