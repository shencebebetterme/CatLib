/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:39:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.Families
public import CatLib.CategoryTheory.Homological.AugmentationModule
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # The period of a principal augmentation ideal

For a finite-dimensional Hopf algebra, if a central element generates
the augmentation ideal, right multiplication by it has kernel equal
to the one-dimensional space of left integrals. This gives a periodic
projective resolution, including when normalized integrals do not exist.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology
open CategoryTheory CategoryTheory.Abelian YonedaAlgebra
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "ε" => Bialgebra.counitAlgHom k H

/-- The regular module surjects onto the tensor unit via the counit. -/
def augmentation : H →ₗ[H] trivial k H :=
  (ε).augmentationLinearMap

private theorem finite_of_module_finite (M : ModuleCat.{u} H) [Module.Finite H M] :
    FiniteDimensional k M := Module.Finite.trans H M

/-- Splice a pair exact at both middle terms. -/
theorem exists_period_with_middle_terms {P Q : ModuleCat.{u} H}
    [Module.Finite H P]
    (p : P →ₗ[H] trivial k H) (d : Q →ₗ[H] P) (j : trivial k H →ₗ[H] Q)
    (sur : Function.Surjective p) (hp : Function.Exact d p)
    (hd : Function.Exact j d) (hj : Function.Injective j) :
    ∃ s : TwoStep (trivial k H), s.P = P ∧ s.Q = Q ∧ FiniteDimensional k s.K := by
  let K := LinearMap.ker p
  let q := d.codRestrict K fun x => (hp _).mpr ⟨x,rfl⟩
  have exact : Function.Exact j q := fun x => by
    rw [← Subtype.val_inj]
    exact hd x
  have hq : Function.Surjective q := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := (hp x).mp hx
    exact ⟨y, Subtype.ext hy⟩
  let s : TwoStep (trivial k H) := {
    K := ModuleCat.of H K
    P := P
    Q := Q
    i := ModuleCat.ofHom K.subtype
    p := ModuleCat.ofHom (X := P) (Y := trivial k H) p
    j := ModuleCat.ofHom (X := trivial k H) (Y := Q) j
    q := ModuleCat.ofHom q
    w := p.shortComplexKer.zero
    v := ModuleCat.hom_ext (LinearMap.ext fun x => (exact _).mpr ⟨x,rfl⟩)
    first := LinearMap.shortExact_shortComplexKer sur
    second := ModuleCat.shortComplex_shortExact _ exact hj hq }
  let : IsNoetherianRing H := IsNoetherianRing.of_finite k H
  let : Module.Finite H s.K := inferInstanceAs (Module.Finite H K)
  exact ⟨s, rfl,rfl,finite_of_module_finite k H s.K⟩

theorem exists_period_of_pair {P Q : ModuleCat.{u} H}
    [Projective P] [Projective Q] [Module.Finite H P]
    (p : P →ₗ[H] trivial k H) (d : Q →ₗ[H] P) (j : trivial k H →ₗ[H] Q)
    (sur : Function.Surjective p) (hp : Function.Exact d p)
    (hd : Function.Exact j d) (hj : Function.Injective j) :
    ∃ s : TwoStep (trivial k H), Projective s.P ∧ Projective s.Q ∧ FiniteDimensional k s.K := by
  obtain ⟨s, hP, hQ, hK⟩ := exists_period_with_middle_terms k H p d j sur hp hd hj
  exact ⟨s, hP.symm ▸ ‹Projective P›, hQ.symm ▸ ‹Projective Q›, hK⟩

theorem exists_free_period_of_principal (a : H) (comm : ∀ x, x * a = a * x)
    (gen : ∀ x, ε x = 0 ↔ ∃ y, y * a = x) :
    ∃ s : TwoStep (trivial k H), s.P = ModuleCat.of H H ∧
      s.Q = ModuleCat.of H H ∧ FiniteDimensional k s.K := by
  obtain ⟨t, ne, ht⟩ := Hopf.exists_leftIntegral_ne_zero (k := k) (H := H)
  have ha : ε a = 0 := (gen a).mpr ⟨1,one_mul a⟩
  let π := augmentation k H
  have sur : Function.Surjective π := by
    intro c
    exact ⟨algebraMap k H c, (ε).commutes c⟩
  let q := LinearMap.mulRight H a
  let val (x : trivial k H) : k := x
  let j : trivial k H →ₗ[H] H := {
    toFun := fun c => (val c) • t
    map_add' := fun b c => add_smul (val b) (val c) t
    map_smul' := fun x c => by
      change (ε x * (val c)) • t = x * ((val c) • t)
      rw [mul_smul_comm, ht, ← mul_smul, mul_comm]
      rfl }
  have exact : Function.Exact j q := by
    intro x
    change q x = 0 ↔ ∃ c : trivial k H, j c = x
    constructor
    · intro h
      have eq : x * a = 0 := h
      have invt (b : H) : b * x = Coalgebra.counit (R := k) b • x := by
        obtain ⟨y,hy⟩ := (gen (b - algebraMap k H (ε b))).mp
          (by rw [map_sub, (ε).commutes, Algebra.algebraMap_self_apply, sub_self])
        have z : (b - algebraMap k H (ε b)) * x = 0 := by
          rw [← hy, mul_assoc, ← comm, eq, mul_zero]
        rw [sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at z
        exact z
      obtain ⟨c,hc⟩ := Hopf.leftIntegral_eq_smul ne ht invt
      exact ⟨c,hc.symm⟩
    · rintro ⟨c,rfl⟩
      change ((val c) • t) * a = 0
      rw [smul_mul_assoc, comm, ht, show Coalgebra.counit (R := k) a = 0 from ha,
        zero_smul, smul_zero]
  have hj : Function.Injective j := fun c d e =>
    smul_left_injective k ne (show val c • t = val d • t from e)
  exact exists_period_with_middle_terms k H (P := ModuleCat.of H H) (Q := ModuleCat.of H H)
    π q j sur gen exact hj

theorem exists_period_of_principal (a : H) (comm : ∀ x, x * a = a * x)
    (gen : ∀ x, ε x = 0 ↔ ∃ y, y * a = x) :
    ∃ s : TwoStep (trivial k H), Projective s.P ∧ Projective s.Q ∧ FiniteDimensional k s.K := by
  obtain ⟨s, hP, hQ, hK⟩ := exists_free_period_of_principal k H a comm gen
  exact ⟨s, by rw [hP]; infer_instance, by rw [hQ]; infer_instance, hK⟩

/-- A central generator of the augmentation ideal suffices in every characteristic. -/
theorem HasTensorPeriods.of_principal (a : H) (comm : ∀ x, x * a = a * x)
    (gen : ∀ x, ε x = 0 ↔ ∃ y, y * a = x) : HasTensorPeriods k H := by
  obtain ⟨s, p, q, fin⟩ := exists_period_of_principal k H a comm gen
  exact HasTensorPeriods.of_periodic s

theorem of_principal (a : H) (comm : ∀ x, x * a = a * x)
    (gen : ∀ x, ε x = 0 ↔ ∃ y, y * a = x) : FiniteGeneration k H :=
  (HasTensorPeriods.of_principal k H a comm gen).finiteGeneration

/-- A single algebra generator suffices, without a condition on the
characteristic or on the coproduct. -/
theorem exists_free_period_of_monogenic (b : H) (hb : Algebra.adjoin k {b} = ⊤) :
    ∃ s : TwoStep (trivial k H), s.P = ModuleCat.of H H ∧
      s.Q = ModuleCat.of H H ∧ FiniteDimensional k s.K := by
  let a := b - algebraMap k H (ε b)
  have all (x : H) : x ∈ Algebra.adjoin k {b} := hb.symm ▸ Algebra.mem_top
  have central (x : H) : Commute x a :=
    (Algebra.commute_of_mem_adjoin_self (all x)).symm.sub_right (Algebra.commutes _ x).symm
  apply exists_free_period_of_principal k H a fun x => (central x).eq
  intro x
  have decomp : ∃ y, y*a = x - algebraMap k H (ε x) := by
    induction all x using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨1,one_mul _⟩
    | algebraMap r => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u+v, by rw [add_mul, hu, hv, map_add, map_add]; abel⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      refine ⟨u*y + algebraMap k H (ε x)*v, ?_⟩
      rw [add_mul, mul_assoc, (central y).eq, ← mul_assoc, hu,
        mul_assoc (algebraMap k H (ε x)), hv, sub_mul, mul_sub, map_mul, map_mul]
      abel
  constructor
  · intro h
    simpa [h] using decomp
  · rintro ⟨y,rfl⟩
    simp [a]

theorem HasTensorPeriods.of_monogenic (b : H) (hb : Algebra.adjoin k {b} = ⊤) :
    HasTensorPeriods k H := by
  obtain ⟨s,hP,hQ,hK⟩ := exists_free_period_of_monogenic k H b hb
  let : Projective s.P := by rw [hP]; infer_instance
  let : Projective s.Q := by rw [hQ]; infer_instance
  exact HasTensorPeriods.of_periodic s

theorem of_monogenic (b : H) (hb : Algebra.adjoin k {b} = ⊤) : FiniteGeneration k H :=
  (HasTensorPeriods.of_monogenic k H b hb).finiteGeneration

theorem cyclic_generator (G : Type v) [Group G] [Finite G] [IsCyclic G] :
    ∃ b : MonoidAlgebra k G, Algebra.adjoin k {b} = ⊤ := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := G)
  refine ⟨MonoidAlgebra.of k G g, ?_⟩
  refine top_unique fun x hx => ?_
  clear hx
  induction x using MonoidAlgebra.induction_on with
  | of x =>
    obtain ⟨n,rfl⟩ := hg x
    rw [map_pow]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
  | add _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | smul _ _ hx => exact Subalgebra.smul_mem _ hx _

/-- In particular the full cohomology algebra and every finite-dimensional
coefficient module are finitely generated for cyclic groups, including at
primes dividing the group order. -/
theorem of_cyclic (G : Type u) [Group G] [Finite G] [IsCyclic G] :
    FiniteGeneration k (MonoidAlgebra k G) := by
  obtain ⟨b,hb⟩ := cyclic_generator k G
  exact of_monogenic k _ b hb

end CatLib.HopfCohomology
