/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:35:16 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.ExtInterchange
public import Mathlib.RingTheory.FiniteType
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Finite generation from periodic resolutions

For a two-step periodic resolution of an object, a fixed degree-two
extension class generates the high-degree part of its Yoneda algebra.
Exact functors give the same conclusion at the target whenever the two
middle objects remain projective.
-/

@[expose] public section
noncomputable section
namespace CatLib.YonedaAlgebra
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Convert generation under a left algebra action to an explicit linear combination.
The acting algebra can be noncommutative. -/
theorem coefficients_of_generators {k A B : Type*} [Field k] [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) {n : ℕ} (g : Fin n → B)
    (h : ∀ U : Submodule k B, (∀ i, g i ∈ U) →
      (∀ a x, x ∈ U → φ a * x ∈ U) → ∀ x, x ∈ U) :
    ∀ x : B, ∃ a : Fin n → A, x = ∑ i, φ (a i) * g i := by
  let U : Submodule k B := {
    carrier := {x | ∃ a : Fin n → A, x = ∑ i, φ (a i) * g i}
    zero_mem' := ⟨fun _ => 0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      exact ⟨fun i => a i + b i, by simp [add_mul, Finset.sum_add_distrib]⟩
    smul_mem' := by
      rintro c _ ⟨a,rfl⟩
      exact ⟨fun i => c • a i, by simp [Finset.smul_sum]⟩ }
  refine h U ?_ ?_
  · intro i
    exact ⟨fun j => if j = i then 1 else 0, by simp⟩
  · rintro b _ ⟨a,rfl⟩
    exact ⟨fun i => b * a i, by simp [Finset.mul_sum, mul_assoc]⟩

variable {C : Type*} [Category* C] [Abelian C] [HasExt C] {X : C}

/-- One period of an exact complex, recorded as its two short exact sequences. -/
structure TwoStep (X : C) where
  K : C
  P : C
  Q : C
  i : K ⟶ P
  p : P ⟶ X
  j : X ⟶ Q
  q : Q ⟶ K
  w : i ≫ p = 0
  v : j ≫ q = 0
  first : (ShortComplex.mk i p w).ShortExact
  second : (ShortComplex.mk j q v).ShortExact

namespace TwoStep

variable (s : TwoStep X)

/-- The splice of the two short exact sequences. -/
def period : Ext X X 2 := s.first.extClass.comp s.second.extClass rfl

variable {D : Type*} [Category* D] [Abelian D] [HasExt D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {M : D} (e : F.obj X ≅ M) [hP : Projective (F.obj s.P)] [hQ : Projective (F.obj s.Q)]

include hP hQ in
theorem divide {n : ℕ} (x : Ext M M (n + 2)) :
    ∃ y : Ext M M n,
      ((Ext.mk₀ e.inv).comp ((s.period.mapExactFunctor F).comp (Ext.mk₀ e.hom)
        (add_zero _)) (zero_add _)).comp y (add_comm 2 n) = x := by
  let p := s.first.map_of_exact F
  let q := s.second.map_of_exact F
  let x' := (Ext.mk₀ e.hom).comp x (zero_add _)
  obtain ⟨z,hz⟩ := Ext.contravariant_sequence_exact₃ p M x'
    ((Ext.mk₀ (F.map s.p)).comp x' (zero_add _)).eq_zero_of_projective (add_comm 1 (n+1))
  obtain ⟨t,ht⟩ := Ext.contravariant_sequence_exact₃ q M z
    ((Ext.mk₀ (F.map s.q)).comp z (zero_add _)).eq_zero_of_projective (add_comm 1 n)
  refine ⟨(Ext.mk₀ e.inv).comp t (zero_add _), ?_⟩
  rw [period, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
  rw [Ext.comp_assoc _ _ _ (zero_add 2) (add_comm 2 n) (show 0 + 2 + n = n + 2 by omega),
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp,
    Ext.comp_assoc _ _ _ (rfl : 1 + 1 = 2) (add_comm 1 n) (show 1 + 1 + n = n + 2 by omega),
    ht, hz]
  unfold x'
  rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]

variable (k : Type*) [Field k] [Linear k C] [Linear k D] [F.Linear k]

include hP hQ in
theorem periodic_induction (R : YonedaAlgebra M → Prop)
    (zero : R 0) (add : ∀ x y, R x → R y → R (x+y))
    (low₀ : ∀ x : Ext M M 0, R (of 0 x)) (low₁ : ∀ x : Ext M M 1, R (of 1 x))
    (mul : ∀ x, R x → R (x * mapTo k F e (of 2 s.period))) (x : YonedaAlgebra M) : R x := by
  refine YonedaAlgebra.induction_on x zero ?_ add
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact low₀
  | one => exact low₁
  | more n ih _ =>
    intro y
    obtain ⟨z, rfl⟩ := s.divide F e y
    simpa only [mapTo_of, of_mul_of] using mul _ (ih z)


omit [HasExt C] hQ [Linear k C] [F.Linear k] in
include hP e in
theorem finite_low [FiniteDimensional k (M ⟶ M)] [FiniteDimensional k (F.obj s.K ⟶ M)] :
    FiniteDimensional k (Ext M M 0 × Ext M M 1) := by
  let : FiniteDimensional k (Ext M M 0) := Module.Finite.equiv Ext.linearEquiv₀.symm
  let : FiniteDimensional k (Ext (F.obj s.K) M 0) := Module.Finite.equiv Ext.linearEquiv₀.symm
  let p := s.first.map_of_exact F
  let d : Ext (F.obj s.K) M 0 →ₗ[k] Ext (F.obj X) M 1 :=
    p.extClass.precompOfLinear k M (add_comm 1 0)
  have : FiniteDimensional k (Ext (F.obj X) M 1) :=
    Module.Finite.of_surjective d fun x =>
      Ext.contravariant_sequence_exact₃ p M x
        ((Ext.mk₀ (F.map s.p)).comp x (zero_add _)).eq_zero_of_projective (add_comm 1 0)
  have : FiniteDimensional k (Ext M M 1) := by
    apply Module.Finite.of_surjective ((Ext.mk₀ e.inv).precompOfLinear k M (zero_add 1))
    intro x
    refine ⟨(Ext.mk₀ e.hom).comp x (zero_add _), ?_⟩
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add 1)) (zero_add 1) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  infer_instance

private def low : (Ext M M 0 × Ext M M 1) →ₗ[k] YonedaAlgebra M where
  toFun x := of 0 x.1 + of 1 x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r x := by simp only [Prod.smul_fst, Prod.smul_snd, of_smul, smul_add, RingHom.id_apply]

variable [FiniteDimensional k (M ⟶ M)] [FiniteDimensional k (F.obj s.K ⟶ M)]

include hP hQ in
/-- A finite list of degree-zero and degree-one generators, with elimination
by linear combinations and right multiplication by the period. -/
theorem generators :
    ∃ (n : ℕ) (g : Fin n → YonedaAlgebra M), ∀ U : Submodule k (YonedaAlgebra M),
      (∀ i, g i ∈ U) → (∀ x ∈ U, x * mapTo k F e (of 2 s.period) ∈ U) → ∀ x, x ∈ U := by
  let := s.finite_low F e k
  let b := Module.finBasis k (Ext M M 0 × Ext M M 1)
  refine ⟨_, fun i => low k (b i), fun U gen step => ?_⟩
  have base (x : Ext M M 0 × Ext M M 1) : low k x ∈ U := by
    rw [← b.sum_repr x, map_sum]
    exact U.sum_mem fun i _ => by rw [map_smul]; exact U.smul_mem _ (gen i)
  apply s.periodic_induction F e k _ U.zero_mem (fun x y => U.add_mem) _ _ step
  · intro x
    simpa [low] using base (x,0)
  · intro x
    simpa [low] using base (0,x)

include hP hQ in
theorem exists_generators_of_central
    (central : ∀ x, x * mapTo k F e (of 2 s.period) = mapTo k F e (of 2 s.period) * x) :
    ∃ (n : ℕ) (g : Fin n → YonedaAlgebra M), ∀ x : YonedaAlgebra M,
      ∃ a : Fin n → YonedaAlgebra X, x = ∑ i, mapTo k F e (a i) * g i := by
  obtain ⟨n,g,gen⟩ := s.generators F e k
  refine ⟨n,g,coefficients_of_generators (mapTo k F e) g fun U base act =>
    gen U base fun x hx => ?_⟩
  rw [central]
  exact act _ x hx

variable {k} in
theorem finiteType (k : Type*) [Field k] [Linear k C] [Projective s.P] [Projective s.Q]
    [FiniteDimensional k (X ⟶ X)] [FiniteDimensional k (s.K ⟶ X)] :
    Algebra.FiniteType k (YonedaAlgebra X) := by
  let : Projective ((𝟭 C).obj s.P) := inferInstanceAs (Projective s.P)
  let : Projective ((𝟭 C).obj s.Q) := inferInstanceAs (Projective s.Q)
  let : FiniteDimensional k ((𝟭 C).obj s.K ⟶ X) := inferInstanceAs (FiniteDimensional k (s.K ⟶ X))
  obtain ⟨n,g,gen⟩ := s.generators (𝟭 C) (Iso.refl X) k
  let p := mapTo k (𝟭 C) (Iso.refl X) (of 2 s.period)
  let A := Algebra.adjoin k (insert p (Set.range g))
  refine ⟨Subalgebra.fg_def.mpr ⟨_, (Set.finite_range g).insert p, ?_⟩⟩
  refine top_unique fun x _ => gen A.toSubmodule ?_ ?_ x
  · exact fun i => Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  · exact fun y hy => A.mul_mem hy (Algebra.subset_adjoin (Set.mem_insert p _))

end TwoStep
end CatLib.YonedaAlgebra
