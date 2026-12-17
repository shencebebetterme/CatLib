/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:35:53 +08:00
-/
module

public import CatLib.RepresentationTheory.Unitary
public import Mathlib.Algebra.Lie.Semisimple.Lemmas
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Maschke

/-! # Tensor products of group and Lie algebra representations (EGNO 4.12.1)

A representation has the same invariant subspaces as any other action spanning
the same space of endomorphisms. This gives the reduction to the image, where
Maschke applies to finite images. The unitary case uses the tensor inner product.
Lie's theorem shows that every solvable ideal acts by scalars on the tensor
product of triangularizable irreducibles. For a solvable Lie algebra this
makes every subspace invariant.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace CatLib.RepresentationTheory

variable {k G H V W : Type*} [Field k]

section Image

variable [Monoid G] [Monoid H] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (σ : Representation k H V)

/-- A subrepresentation is stable under the full linear span of the image. -/
theorem apply_mem_of_mem_span (U : Subrepresentation ρ) {a : Module.End k V}
    (ha : a ∈ Submodule.span k (Set.range ρ)) {v : V} (hv : v ∈ U) : a v ∈ U := by
  induction ha using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    exact U.apply_mem_toSubmodule g hv
  | zero => exact U.toSubmodule.zero_mem
  | add f g _ _ hf hg => exact U.toSubmodule.add_mem hf hg
  | smul c f _ hf => exact U.toSubmodule.smul_mem c hf

/-- Equality of the linear spans of the two actions identifies their lattices
of subrepresentations, even when the acting monoids differ. -/
def subrepresentationEquivOfSpanEq
    (h : Submodule.span k (Set.range ρ) = Submodule.span k (Set.range σ)) :
    Subrepresentation ρ ≃o Subrepresentation σ where
  toFun U := ⟨U.toSubmodule, fun g _ hv =>
    apply_mem_of_mem_span ρ U (h.symm ▸ Submodule.subset_span ⟨g, rfl⟩) hv⟩
  invFun U := ⟨U.toSubmodule, fun g _ hv =>
    apply_mem_of_mem_span σ U (h ▸ Submodule.subset_span ⟨g, rfl⟩) hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The complete reducibility of an action depends only on the span of its image. -/
theorem semisimple_iff_of_span_eq
    (h : Submodule.span k (Set.range ρ) = Submodule.span k (Set.range σ)) :
    ρ.IsSemisimpleRepresentation ↔ σ.IsSemisimpleRepresentation :=
  (subrepresentationEquivOfSpanEq ρ σ h).complementedLattice_iff

end Image

section Group

variable [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W)

/-- A group of arbitrary cardinality acting through finitely many operators is
completely reducible in characteristic zero. The vector space may be infinite-dimensional. -/
theorem semisimple_of_finite_image [CharZero k] (h : (Set.range ρ).Finite) :
    ρ.IsSemisimpleRepresentation := by
  let U := ρ.asGroupHom.range
  let τ : Representation k U V := (Units.coeHom _).comp U.subtype
  have hr : Set.range ρ = Set.range τ := by
    ext a
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨ρ.asGroupHom g, g, rfl⟩, rfl⟩
    · rintro ⟨⟨u, g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
  have inj : Function.Injective τ := fun a b e => Subtype.ext (Units.ext e)
  have : Finite U := (Set.finite_range_iff inj).mp (hr ▸ h)
  have : NeZero (Nat.card U : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact (semisimple_iff_of_span_eq ρ τ (congrArg (Submodule.span k) hr)).mpr inferInstance

/-- EGNO 4.12.1 for finite images of an arbitrary group. Neither irreducibility
nor finite dimension of the factors is required. -/
theorem chevalley_group_of_finite_image [CharZero k]
    (hρ : (Set.range ρ).Finite) (hσ : (Set.range σ).Finite) :
    (ρ.tprod σ).IsSemisimpleRepresentation := by
  apply semisimple_of_finite_image
  apply ((hρ.prod hσ).image fun p => TensorProduct.map p.1 p.2).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨(ρ g, σ g), ⟨⟨g, rfl⟩, ⟨g, rfl⟩⟩, rfl⟩

end Group

section Commuting

variable [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W) [IsAlgClosed k]
    [FiniteDimensional k V] [FiniteDimensional k W] [ρ.IsIrreducible] [σ.IsIrreducible]

/-- By Schur's lemma, an irreducible action with commutative image acts by scalars. -/
theorem scalar_action_of_commute (hρ : ∀ g h, Commute (ρ g) (ρ h)) (g : G) :
    ∃ a : k, ∀ v : V, ρ g v = a • v := by
  let f : Representation.IntertwiningMap ρ ρ := ⟨ρ g, fun h => hρ g h⟩
  obtain ⟨a, ha⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective f
  exact ⟨a, fun v => congrArg (fun t : Representation.IntertwiningMap ρ ρ => t v) ha.symm⟩

/-- EGNO 4.12.1 for irreducibles with individually commutative images over an
algebraically closed field. This includes arbitrary abelian groups in any characteristic. -/
theorem chevalley_group_of_commute (hρ : ∀ g h, Commute (ρ g) (ρ h))
    (hσ : ∀ g h, Commute (σ g) (σ h)) : (ρ.tprod σ).IsSemisimpleRepresentation := by
  have scalar (g : G) : ∃ a : k, ∀ t : V ⊗[k] W, ρ.tprod σ g t = a • t := by
    obtain ⟨a, ha⟩ := scalar_action_of_commute ρ hρ g
    obtain ⟨b, hb⟩ := scalar_action_of_commute σ hσ g
    refine ⟨a * b, fun t => ?_⟩
    induction t using TensorProduct.inductionOn with
    | tmul v w => rw [Representation.tprod_apply, TensorProduct.map_tmul, ha, hb,
        TensorProduct.smul_tmul_smul]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
  constructor
  intro U
  obtain ⟨P, hP⟩ := U.toSubmodule.exists_isCompl
  let Q : Subrepresentation (ρ.tprod σ) := ⟨P, fun g v hv => by
    obtain ⟨a, ha⟩ := scalar g
    rw [ha]
    exact P.smul_mem _ hv⟩
  exact ⟨Q, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hP.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hP.sup_eq_top)⟩

end Commuting

/-- Tensor products of finite-dimensional unitary representations of an arbitrary
group are completely reducible, including when the image is infinite. -/
theorem chevalley_group_of_unitary [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w)
    (hσ : ∀ g v w, inner ℂ (σ g v) (σ g w) = inner ℂ v w) :
    (ρ.tprod σ).IsSemisimpleRepresentation := by
  apply unitaryRepresentation_semisimple
  exact fun g => TensorProduct.inner_map_map ((ρ g).isometryOfInner (hρ g))
    ((σ g).isometryOfInner (hσ g))

section Lie

open LieModule LieAlgebra

variable (k L V W : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
  [Module.Finite k V] [IsTriangularizable k L V] [IsIrreducible k L V]
  [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
  [Module.Finite k W] [IsTriangularizable k L W] [IsIrreducible k L W]

/-- On an irreducible module, every solvable ideal acts by scalars. The
weight space supplied by Lie's theorem is stable under the ambient algebra. -/
theorem scalar_action_of_solvable_ideal (I : LieIdeal k L) [IsSolvable I] :
    ∃ χ : Module.Dual k I, ∀ (x : I) (v : V), ⁅(x : L), v⁆ = χ x • v := by
  have := nontrivial_of_isIrreducible k L V
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable k I V
  let N : LieSubmodule k L V := weightSpaceOfIsLieTower k V χ
  have : Nontrivial N := hχ
  have ht := N.eq_top_of_isIrreducible k L V
  refine ⟨χ, fun x v => (mem_weightSpace χ v).mp ?_ x⟩
  change v ∈ N
  rw [ht]
  exact LieSubmodule.mem_top _

/-- For a solvable Lie algebra the whole module is a single weight space. -/
theorem scalar_action_of_solvable [IsSolvable L] :
    ∃ χ : Module.Dual k L, ∀ (x : L) (v : V), ⁅x, v⁆ = χ x • v := by
  obtain ⟨χ, hχ⟩ := scalar_action_of_solvable_ideal k L V ⊤
  let i : L →ₗ[k] (⊤ : LieIdeal k L) :=
    LinearMap.codRestrict _ LinearMap.id fun x => LieSubmodule.mem_top x
  exact ⟨χ.comp i, fun x => hχ (i x)⟩

/-- On tensor products, the two scalar characters of a solvable ideal add.
In particular this applies to the solvable radical of a finite-dimensional algebra. -/
theorem tensor_scalar_action_of_solvable_ideal (I : LieIdeal k L) [IsSolvable I] :
    ∃ χ : Module.Dual k I, ∀ (x : I) (v : V ⊗[k] W), ⁅(x : L), v⁆ = χ x • v := by
  obtain ⟨χ, hχ⟩ := scalar_action_of_solvable_ideal k L V I
  obtain ⟨ψ, hψ⟩ := scalar_action_of_solvable_ideal k L W I
  refine ⟨χ + ψ, fun x v => ?_⟩
  change ⁅(x : L), v⁆ = (χ x + ψ x) • v
  induction v using TensorProduct.inductionOn with
  | tmul v w =>
    rw [TensorProduct.LieModule.lie_tmul_right, hχ, hψ, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, add_smul]
  | add u v hu hv => rw [lie_add, hu, hv, smul_add]

/-- Restricting to a subalgebra that spans the ambient algebra together with
a solvable ideal preserves the lattice of invariant subspaces of this tensor
product. In particular one can restrict to a Levi factor when given. -/
def lieTensorSubmoduleEquiv (I : LieIdeal k L) [IsSolvable I] (A : LieSubalgebra k L)
    (h : ∀ x : L, ∃ (a : A) (i : I), x = (a : L) + (i : L)) :
    LieSubmodule k L (V ⊗[k] W) ≃o LieSubmodule k A (V ⊗[k] W) where
  toFun U := ⟨U.toSubmodule, fun {x v} hv => U.lie_mem (x := (x : L)) hv⟩
  invFun U := ⟨U.toSubmodule, by
    intro x v hv
    obtain ⟨a, i, rfl⟩ := h x
    obtain ⟨χ, hχ⟩ := tensor_scalar_action_of_solvable_ideal k L V W I
    rw [add_lie, hχ]
    exact U.toSubmodule.add_mem (U.lie_mem (x := a) hv) (U.toSubmodule.smul_mem _ hv)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- EGNO 4.12.1 for solvable Lie algebras in characteristic zero. The splitting
hypotheses on the actions are automatic over an algebraically closed field.
Complete reducibility means every Lie submodule has an invariant complement. -/
theorem chevalley_lie_of_solvable [IsSolvable L] :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) := by
  obtain ⟨χ, hχ⟩ := tensor_scalar_action_of_solvable_ideal k L V W ⊤
  constructor
  intro U
  obtain ⟨P, hP⟩ := U.toSubmodule.exists_isCompl
  let Q : LieSubmodule k L (V ⊗[k] W) :=
    ⟨P, fun {x v} hv => by
      rw [hχ ⟨x, LieSubmodule.mem_top _⟩]
      exact P.smul_mem _ hv⟩
  exact ⟨Q, LieSubmodule.isCompl_toSubmodule.mp hP⟩

end Lie

open LieModule LieAlgebra

/-- Over a characteristic-zero field splitting the action, an irreducible module for
a solvable Lie algebra has `finrank K V = 1`. Lie's theorem makes every line invariant. -/
theorem finrank_eq_one_of_isSolvable_of_isIrreducible
    (K L V : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [LieRingModule L V] [LieModule K L V]
    [LieAlgebra.IsSolvable L] [LieModule.IsTriangularizable K L V]
    [LieModule.IsIrreducible K L V] : Module.finrank K V = 1 := by
  have := LieModule.nontrivial_of_isIrreducible K L V
  obtain ⟨χ, hχ⟩ := scalar_action_of_solvable K L V
  obtain ⟨v,hv0⟩ := exists_ne (0 : V)
  let line : LieSubmodule K L V :=
    { Submodule.span K {v} with
      lie_mem := fun {x w} hw ↦ hχ x w ▸ Submodule.smul_mem _ _ hw }
  have hline : line = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top line).resolve_left (by
    intro h
    have hv' : v ∈ line := Submodule.mem_span_singleton_self _
    rw [h] at hv'
    exact hv0 hv')
  apply (finrank_eq_one_iff_of_nonzero' v hv0).mpr
  intro w
  exact Submodule.mem_span_singleton.mp (show w ∈ line from hline ▸ LieSubmodule.mem_top w)
/-- In an irreducible triangularizable module the commutator `⁅x,y⁆` with an
element `y` of a solvable ideal acts as zero (Kirillov, Theorem 5.43). -/
theorem solvableIdeal_bracket_acts_trivially
    (k L V : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
    [Module.Finite k V] [IsTriangularizable k L V] [IsIrreducible k L V]
    (I : LieIdeal k L) [IsSolvable I] (x : L) (y : I) (v : V) : ⁅⁅x,(y : L)⁆,v⁆ = 0 := by
  obtain ⟨χ, hχ⟩ := scalar_action_of_solvable_ideal k L V I
  rw [lie_lie, hχ y v, lie_smul, hχ y, sub_self]
end CatLib.RepresentationTheory
