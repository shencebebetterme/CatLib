/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:39:32 +08:00
-/
module

public import CatLib.RepresentationTheory.NormalInvariants
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Common fixed vectors for unipotent actions

The fixed-vector step in EGNO 4.12.2 only needs elementwise unipotence.
Over an algebraically closed field the trace pairing and the Jacobson
density theorem show that an irreducible unipotent action is trivial.
Taking a nonzero coordinate in a basis of the algebraic closure then
descends a common fixed vector to the ground field. Neither the group
nor its image is required to be finite.
-/

@[expose] public section
namespace CatLib.RepresentationTheory

open scoped MonoidAlgebra
open Module (End)

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V)

/-- Burnside's theorem for a finite-dimensional irreducible representation:
the group algebra acts by the full endomorphism algebra. -/
theorem asAlgebraHom_surjective_of_irreducible [IsAlgClosed k] [ρ.IsIrreducible] :
    Function.Surjective ρ.asAlgebraHom := by
  intro f
  let f' : End (End k[G] ρ.asModule) ρ.asModule :=
    { toFun := fun v => ρ.asModuleEquiv.symm (f (ρ.asModuleEquiv v))
      map_add' := by simp
      map_smul' := by
        intro a v
        obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 a
        change ρ.asModuleEquiv.symm (f (ρ.asModuleEquiv (c • v))) =
          c • ρ.asModuleEquiv.symm (f (ρ.asModuleEquiv v))
        simp }
  have := Module.Finite.of_restrictScalars_finite k (End k[G] ρ.asModule) ρ.asModule
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective f'
  exact ⟨a, LinearMap.ext fun v => LinearMap.congr_fun ha (ρ.asModuleEquiv.symm v)⟩

/-- An irreducible representation by unipotent maps is trivial. Trace is
constant on the group, so every difference `ρ g - 1` pairs to zero with
the group algebra, hence with every rank-one operator. -/
theorem isTrivial_of_irreducible_of_unipotent_of_isAlgClosed [IsAlgClosed k] [ρ.IsIrreducible]
    (unipotent : ∀ g : G, IsNilpotent (ρ g - 1)) : ρ.IsTrivial where
  out g := by
    have tr (h : G) : LinearMap.trace k V (ρ h) = LinearMap.trace k V 1 := by
      rw [← sub_eq_zero, ← map_sub]
      exact (LinearMap.isNilpotent_trace_of_isNilpotent (unipotent h)).eq_zero
    have orth (a : k[G]) : LinearMap.trace k V ((ρ g - 1) * ρ.asAlgebraHom a) = 0 := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, mul_add, map_add, ha, hb, add_zero]
      | single h c =>
        rw [Representation.asAlgebraHom_single, mul_smul_comm, map_smul, sub_mul, one_mul,
          ← map_mul, map_sub, tr, tr h, sub_self, smul_zero]
    apply sub_eq_zero.mp
    refine LinearMap.ext fun v => ?_
    change (ρ g - 1) v = 0
    by_contra hv
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv
    obtain ⟨a, ha⟩ := asAlgebraHom_surjective_of_irreducible ρ (φ.smulRight v)
    have e : (ρ g - 1) * φ.smulRight v = φ.smulRight ((ρ g - 1) v) := by
      ext x
      simp
    have h := orth a
    rw [ha, e, LinearMap.trace_smulRight, hφ] at h
    exact one_ne_zero h

/-- Choose a simple constituent inside a nonzero subrepresentation, using
only the descending chain condition on subspaces. -/
theorem exists_irreducible_subrepresentation (W : Subrepresentation ρ) (ne : W ≠ ⊥) :
    ∃ S : Subrepresentation ρ, S ≤ W ∧ S ≠ ⊥ ∧ S.toRepresentation.IsIrreducible := by
  obtain ⟨S, ⟨le, nz⟩, minimal⟩ := exists_minimalFor_of_wellFoundedLT
    (fun S : Subrepresentation ρ => S ≤ W ∧ S ≠ ⊥) Subrepresentation.toSubmodule ⟨W, le_rfl, ne⟩
  refine ⟨S, le, nz, ?_⟩
  have inj := Submodule.map_injective_of_injective S.toSubmodule.subtype_injective
  refine { exists_pair_ne := ⟨⊤, ⊥, ?_⟩, eq_bot_or_eq_top := fun T => ?_ }
  · intro h
    have eq := congrArg (Submodule.map S.toSubmodule.subtype)
      (congrArg Subrepresentation.toSubmodule h)
    change Submodule.map _ ⊤ = Submodule.map _ ⊥ at eq
    rw [Submodule.map_subtype_top, Submodule.map_bot] at eq
    exact nz (Subrepresentation.toSubmodule_injective eq)
  · let L : Subrepresentation ρ :=
      { toSubmodule := T.toSubmodule.map S.toSubmodule.subtype
        apply_mem_toSubmodule := by
          rintro g _ ⟨x, hx, rfl⟩
          exact ⟨_, T.apply_mem_toSubmodule g hx, rfl⟩ }
    have sub : L ≤ S := S.toSubmodule.map_subtype_le T.toSubmodule
    by_cases h : L = ⊥
    · left
      apply Subrepresentation.toSubmodule_injective
      apply inj
      exact (congrArg Subrepresentation.toSubmodule h).trans (Submodule.map_bot _).symm
    · right
      apply Subrepresentation.toSubmodule_injective
      apply inj
      exact (le_antisymm (show L.toSubmodule ≤ S.toSubmodule from sub)
        (minimal ⟨sub.trans le, h⟩ sub)).trans S.toSubmodule.map_subtype_top.symm

omit [FiniteDimensional k V] in
private theorem restrict_unipotent (unipotent : ∀ g : G, IsNilpotent (ρ g - 1))
    (S : Subrepresentation ρ) (g : G) : IsNilpotent (S.toRepresentation g - 1) :=
  Module.End.isNilpotent.restrict (p := S.toSubmodule) (f := ρ g - 1)
    (fun _ hx => S.toSubmodule.sub_mem (S.apply_mem_toSubmodule g hx) hx) (unipotent g)

/-- A nonzero unipotent representation contains a trivial simple subrepresentation. -/
theorem exists_nonzero_fixed_of_unipotent_of_isAlgClosed
    [IsAlgClosed k] [Nontrivial V] (unipotent : ∀ g : G, IsNilpotent (ρ g - 1)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  have h : (⊤ : Subrepresentation ρ) ≠ ⊥ := by
    intro e
    exact (top_ne_bot : (⊤ : Submodule k V) ≠ ⊥) (congrArg Subrepresentation.toSubmodule e)
  obtain ⟨S, _, nz, simple⟩ := exists_irreducible_subrepresentation ρ ⊤ h
  have triv := isTrivial_of_irreducible_of_unipotent_of_isAlgClosed S.toRepresentation
    (restrict_unipotent ρ unipotent S)
  obtain ⟨v, hv, nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S.toSubmodule)
    (fun e => nz (Subrepresentation.toSubmodule_injective e))
  refine ⟨v, nv, fun g => ?_⟩
  exact Subrepresentation.toRepresentation_apply_mk.mp (LinearMap.congr_fun (triv.out g) ⟨v, hv⟩)

open scoped TensorProduct

omit [FiniteDimensional k V] in
/-- If a field extension produces a nonzero invariant, one of its coordinates
in any basis of the extension is a nonzero invariant over the original field. -/
theorem exists_nonzero_fixed_of_baseChange {K : Type*} [Field K] [Algebra k K]
    (x : K ⊗[k] V) (hx : x ≠ 0) (fixed : ∀ g, (ρ g).baseChange K x = x) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  classical
  let b := Module.Free.chooseBasis k K
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := V) b
  have ne : ∃ i, e x i ≠ 0 := by
    by_contra! h
    exact hx (e.injective (by ext i; simp [h]))
  obtain ⟨i, hi⟩ := ne
  refine ⟨e x i, hi, fun g => ?_⟩
  have intertwine (y : K ⊗[k] V) : ρ g (e y i) = e ((ρ g).baseChange K y) i := by
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
    | tmul a v => simp [e]
  rw [intertwine, fixed]

/-- Every nonzero finite-dimensional representation by unipotent maps has
a nonzero common fixed vector, over an arbitrary field. -/
theorem exists_nonzero_fixed_of_unipotent [Nontrivial V]
    (unipotent : ∀ g : G, IsNilpotent (ρ g - 1)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g, ρ g v = v := by
  let K := AlgebraicClosure k
  let base := End.baseChangeHom k K V
  let σ : Representation K G (K ⊗[k] V) := base.toMonoidHom.comp ρ
  have nil (g : G) : IsNilpotent (σ g - 1) := by
    change IsNilpotent (base (ρ g) - 1)
    simpa only [map_sub, map_one] using (unipotent g).map base
  have : Nontrivial (K ⊗[k] V) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
    refine ⟨⟨1 ⊗ₜ[k] v, 0, fun h => hv ?_⟩⟩
    simpa [hφ] using congrArg (fun y => TensorProduct.lid k V (φ.rTensor V y)) h
  obtain ⟨x, hx, fixed⟩ := exists_nonzero_fixed_of_unipotent_of_isAlgClosed σ nil
  exact exists_nonzero_fixed_of_baseChange ρ x hx fixed

section Normal
variable (U : Subgroup G) [U.Normal] [ρ.IsSemisimpleRepresentation]

/-- In a completely reducible representation, a normal subgroup acting by
unipotent operators acts trivially (the abstract group step of EGNO 4.12.2). -/
theorem isTrivial_of_semisimple_of_normal_unipotent
    (unipotent : ∀ u : U, IsNilpotent (ρ u - 1)) :
    Representation.IsTrivial (ρ.comp U.subtype) := by
  apply isTrivial_of_semisimple_of_normal_fixed ρ U
  intro W ne
  let S : Subrepresentation (ρ.comp U.subtype) :=
    ⟨W.toSubmodule, fun u => W.apply_mem_toSubmodule u⟩
  have : Nontrivial S.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h => ne (Subrepresentation.toSubmodule_injective h))
  obtain ⟨v, nz, fixed⟩ := exists_nonzero_fixed_of_unipotent S.toRepresentation
    (restrict_unipotent _ unipotent S)
  exact ⟨v, v.property, fun e => nz (Subtype.ext e), fun u =>
    Subrepresentation.toRepresentation_apply_coe.mp (fixed u)⟩

/-- A faithful completely reducible linear action rules out any nontrivial
normal subgroup consisting of unipotent operators. -/
theorem eq_bot_of_faithful_of_normal_unipotent (faithful : Function.Injective ρ)
    (unipotent : ∀ u : U, IsNilpotent (ρ u - 1)) : U = ⊥ :=
  eq_bot_of_faithful_of_isTrivial ρ U faithful
    (isTrivial_of_semisimple_of_normal_unipotent ρ U unipotent)

end Normal

/-- Over any field, an irreducible unipotent representation is trivial. -/
theorem isTrivial_of_irreducible_of_unipotent [ρ.IsIrreducible]
    (unipotent : ∀ g : G, IsNilpotent (ρ g - 1)) : ρ.IsTrivial := by
  have : Nontrivial V := IsSimpleModule.nontrivial k[G] ρ.asModule
  obtain ⟨v, hv, fixed⟩ := exists_nonzero_fixed_of_unipotent ρ unipotent
  have h := isTrivial_of_irreducible_of_normal_fixed ρ ⊤ hv (fun g => fixed g)
  exact ⟨fun g => h.out ⟨g, Subgroup.mem_top _⟩⟩

end CatLib.RepresentationTheory
