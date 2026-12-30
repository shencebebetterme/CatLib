/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:02:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterRestriction
public import Mathlib.Topology.Algebra.Ring.Basic

/-! # Distinguishing geometric companions

The dense tests are in the arithmetic group. The comparison of characters
is on the geometric subgroup, where only the closure of the image needs
to be normal. The two coefficient embeddings give different topologies.
Equality on the tests can be transported even though the change of
coefficient field need not be continuous.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion

open Module Set
variable {G A V : Type} [Group G] [Group A] [TopologicalSpace A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {K L : Type} [Field K] [TopologicalSpace K] [T2Space K]
  [Field L] [TopologicalSpace L] [T2Space L]

/-- Continuity of the matrix coefficients after a field embedding.
No topology on V or continuity of the field embedding is required. -/
def ContinuousAtPlace (ι : ℂ →+* L) (ρ : Representation ℂ A V) : Prop :=
  ∀ f : End ℂ V →ₗ[ℂ] ℂ, Continuous fun a => ι (f (ρ a))

variable {ι : ℂ →+* L} {ρ τ : Representation ℂ A V}

omit [FiniteDimensional ℂ V] in
theorem closed_equations (hρ : ContinuousAtPlace ι ρ) (hτ : ContinuousAtPlace ι τ)
    (P Q : End ℂ V →ₗ[ℂ] End ℂ V) :
    IsClosed {a | P (ρ a) = Q (τ a)} := by
  let H (f : End ℂ V →ₗ[ℂ] ℂ) := {a | ι (f (P (ρ a))) = ι (f (Q (τ a)))}
  have eq : {a | P (ρ a) = Q (τ a)} = ⋂ f, H f := by
    ext a
    rw [mem_iInter]
    constructor
    · intro h f
      exact congrArg (fun x => ι (f x)) (show P (ρ a) = Q (τ a) from h)
    intro h
    by_contra he
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr he)
    have e : f (P (ρ a)) = f (Q (τ a)) := ι.injective (h f)
    rw [map_sub,e,sub_self] at hf
    exact zero_ne_one hf
  rw [eq]
  exact isClosed_iInter fun f => isClosed_eq (hρ (f.comp P)) (hτ (f.comp Q))

/-- The conjugacy condition satisfied when the image is dense in a
normal geometric subgroup. -/
def NormalImage (s : G →* A) : Prop :=
  ∀ a g, a * s g * a⁻¹ ∈ closure (range s)

variable {s : G →* A}

theorem trace_near (hs : NormalImage s) (hρ : ContinuousAtPlace ι ρ)
    (hτ : ContinuousAtPlace ι τ) (dρ : determinantFinite ρ) (dτ : determinantFinite τ)
    (irr : (pull ρ s).IsIrreducible)
    (h : ∀ g, LinearMap.trace ℂ V (ρ (s g)) = LinearMap.trace ℂ V (τ (s g))) :
    ∃ U : Set A, IsOpen U ∧ range s ⊆ U ∧
      ∀ a ∈ U, LinearMap.trace ℂ V (ρ a) = LinearMap.trace ℂ V (τ a) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (pull ρ s).asModule
  obtain ⟨e,he⟩ := conjugate_of_trace (pull ρ s) (pull τ s) irr h
  change ∀ g, e.conj (ρ (s g)) = τ (s g) at he
  have hc (a) (g) : e.conj (ρ (a * s g * a⁻¹)) = τ (a * s g * a⁻¹) :=
    closure_minimal (s := range s) (by rintro _ ⟨i,rfl⟩; exact he i)
      (closed_equations hρ hτ e.conj.toLinearMap LinearMap.id) (hs a g)
  let C := {c : ℂ | ∃ a, τ a = c • e.conj (ρ a)} \ {1}
  let B (c : ℂ) := {a | τ a = c • e.conj (ρ a)}
  have closed : IsClosed (⋃ c ∈ C, B c) :=
    (show C.Finite from (finite_scalars ρ τ dρ dτ e).sdiff).isClosed_biUnion fun c _ =>
      closed_equations hτ hρ LinearMap.id (c • e.conj.toLinearMap)
  refine ⟨_,closed.isOpen_compl,?_,?_⟩
  · rintro _ ⟨g,rfl⟩ hbad
    obtain ⟨c,hc',eq⟩ := mem_iUnion₂.mp hbad
    change τ (s g) = c • e.conj (ρ (s g)) at eq
    rw [he] at eq
    have nn : τ (s g) ≠ 0 := by
      intro hz
      have eq' := τ.self_inv_apply (s g)
      simp [hz] at eq'
      obtain ⟨v,hv⟩ := exists_ne (0 : V)
      exact hv (eq' v).symm
    exact hc'.2 (smul_left_injective ℂ nn (eq.symm.trans (one_smul ℂ _).symm))
  intro a ha
  obtain ⟨c,ec⟩ := scalar_of_restriction s ρ τ irr e he a (hc a)
  have eq : c = 1 := by
    by_contra hne
    exact ha (mem_iUnion₂.mpr ⟨c,⟨⟨a,ec⟩,hne⟩,ec⟩)
  rw [ec,eq,one_smul,LinearMap.trace_conj']

/-- A dense system of matching arithmetic traces separates the resulting
geometric characters. -/
theorem separate {ρ' τ' : Representation ℂ A V} {κ : ℂ →+* K} {D : Set A}
    (hs : NormalImage s) (dense : Dense D)
    (hρ : ContinuousAtPlace ι ρ) (hτ : ContinuousAtPlace ι τ)
    (dρ : determinantFinite ρ) (dτ : determinantFinite τ)
    (irr : (pull ρ s).IsIrreducible)
    (u : ContinuousAtPlace κ ρ') (v : ContinuousAtPlace κ τ')
    (p : ∀ a ∈ D, LinearMap.trace ℂ V (ρ' a) = LinearMap.trace ℂ V (ρ a))
    (q : ∀ a ∈ D, LinearMap.trace ℂ V (τ' a) = LinearMap.trace ℂ V (τ a))
    (h : ∀ g, LinearMap.trace ℂ V (ρ (s g)) = LinearMap.trace ℂ V (τ (s g))) :
    ∀ g, LinearMap.trace ℂ V (ρ' (s g)) = LinearMap.trace ℂ V (τ' (s g)) := by
  obtain ⟨U,hU,sub,eq⟩ := trace_near hs hρ hτ dρ dτ irr h
  intro g
  apply κ.injective
  refine closure_minimal (s := U ∩ D) ?_
    (isClosed_eq (u (LinearMap.trace ℂ V)) (v (LinearMap.trace ℂ V))) ?_
  · exact fun a ha => congrArg κ ((p a ha.2).trans ((eq a ha.1).trans (q a ha.2).symm))
  exact hU.inter_closure (t := D) ⟨sub ⟨g,rfl⟩,dense _⟩

end CatLib.Frobenius.External.Companion
