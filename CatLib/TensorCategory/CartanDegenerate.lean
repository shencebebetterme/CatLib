/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:01:08 +08:00
-/
module

public import CatLib.TensorCategory.QuantumTraceLaws
public import CatLib.TensorCategory.ExactQuantumTrace
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit
public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # The Cartan determinant of a nonsemisimple tensor category (EGNO 6.6.1)

An isomorphism between the identity and the double dual need not be monoidal.
The traces of its components on the simples give a kernel vector because
the trace on each projective cover vanishes. The entry for the unit is nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

section Traces
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Naturality and cyclicity make the component trace invariant under isomorphism. -/
theorem leftQuantumTrace_natural_iso (a : 𝟭 C ⟶ doubleDual C) {X Y : C} (e : X ≅ Y) :
    leftQuantumTrace (a.app X) = leftQuantumTrace (a.app Y) := by
  have he : a.app X = e.hom ≫ e.inv ≫ a.app X := by simp
  rw [he, FusionCenter.leftQuantumTrace_cyclic, Category.assoc, ← a.naturality e.hom]
  simp

variable [Abelian C] [MonoidalPreadditive C]

/-- The trace of any identification of the simple unit with its double
dual is nonzero. No semisimplicity or monoidal compatibility is needed. -/
theorem leftQuantumTrace_unit_ne_zero [Simple (𝟙_ C)]
    (a : 𝟙_ C ≅ (doubleDual C).obj (𝟙_ C)) : leftQuantumTrace a.hom ≠ 0 := by
  let U := 𝟙_ C
  let e : (Uᘁ : C) ≅ U := rightDualIso (RightRigidCategory.rightDual U).exact exactPairingUnit
  have : Simple (Uᘁ : C) := Simple.of_iso e
  have : Simple (U ⊗ (Uᘁ : C)) := Simple.of_iso (λ_ (Uᘁ : C))
  have := isIso_of_hom_simple (exactPairing_maps_ne_zero U (Uᘁ : C) (id_nonzero U)).1
  have ev := (exactPairing_maps_ne_zero (Uᘁ : C) ((Uᘁ : C)ᘁ : C) (id_nonzero _)).2
  intro h
  apply ev
  apply (cancel_epi (η_ U (Uᘁ : C) ≫ a.hom ▷ (Uᘁ : C))).1
  rw [Category.assoc, comp_zero]
  exact congrArg End.asHom h

end Traces

section Projective
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [RingCategory k C]

include k in
/-- A nonzero trace on a projective would split the unit off `P ⊗ Pᘁ`,
making the unit projective and hence the category semisimple. -/
theorem leftQuantumTrace_projective_eq_zero (nss : ¬ ∀ X : C, IsFiniteSemisimple X)
    {P : C} [Projective P] (a : P ⟶ (doubleDual C).obj P) : leftQuantumTrace a = 0 := by
  by_contra hn
  have := RingCategory.simpleUnit (C := C) k
  let u := η_ P (Pᘁ : C)
  let v := a ▷ (Pᘁ : C) ≫ ε_ (Pᘁ : C) ((Pᘁ : C)ᘁ : C)
  have nz : u ≫ v ≠ 0 := fun h => hn (End.ext h)
  have := isIso_of_hom_simple nz
  have := projective_tensor_right P (Pᘁ : C)
  let r : Retract (𝟙_ C) (P ⊗ (Pᘁ : C)) :=
    ⟨u, v ≫ inv (u ≫ v), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  exact nss ((projective_unit_iff_semisimple k).mp r.projective)

end Projective

section Factors
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C]

/-- Each occurrence of a simple quotient contributes its component trace.
The transformation need not be an isomorphism, let alone a pivotal structure. -/
theorem leftQuantumTrace_factors (a : 𝟭 C ⟶ doubleDual C) {X : C}
    (s : ObjectCompositionSeries X) :
    leftQuantumTrace (a.app X) =
      (s.factors.map (fun i => leftQuantumTrace (a.app i.rep))).sum := by
  induction s with
  | @zero Z hz =>
    have e : a.app Z = 0 := hz.eq_zero_of_src _
    simp only [ObjectCompositionSeries.factors, Multiset.map_zero, Multiset.sum_zero]
    apply End.ext
    simp [leftQuantumTrace, e]
  | snoc S h simple prev ih =>
    rw [leftQuantumTrace_shortExact S h (a.app _) (a.app _) (a.app _)
      (a.naturality S.f) (a.naturality S.g), ih]
    simp [ObjectCompositionSeries.factors,
      leftQuantumTrace_natural_iso a (SimpleClass.repOfIso S.X₃), add_comm]

/-- With finitely many simple classes, collect the equal summands in the
trace formula into their Jordan–Hölder multiplicities. -/
theorem leftQuantumTrace_sum_factors [Fintype (SimpleClass C)] (a : 𝟭 C ⟶ doubleDual C)
    {X : C} (s : ObjectCompositionSeries X) :
    leftQuantumTrace (a.app X) =
      ∑ i : SimpleClass C, s.factors.count i • leftQuantumTrace (a.app i.rep) := by
  rw [leftQuantumTrace_factors a s, Finset.sum_multiset_map_count]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  simp only [Multiset.mem_toFinset] at hi
  simp [Multiset.count_eq_zero_of_notMem hi]

end Factors

namespace SimpleProjectiveCovers
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    [Fintype (SimpleClass C)] (P : SimpleProjectiveCovers C)
    (split : IsSplit k C) (nss : ¬ ∀ X : C, IsFiniteSemisimple X)
    (a : 𝟭 C ⟶ doubleDual C)

local notation "scalar" => AlgEquiv.symm (TensorCategory.unitEndEquiv (k := k) (C := C))

include split nss in
/-- The Cartan matrix annihilates the column of component traces. Its
row `i` records the composition factors of the projective cover `Pᵢ`. -/
theorem cartan_mulVec_leftQuantumTrace :
    (P.cartan k).map (Nat.castRingHom k) *ᵥ
      (fun i : SimpleClass C => scalar (leftQuantumTrace (a.app i.rep))) = 0 := by
  funext i
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) (P.obj i)
  have h := congrArg scalar (leftQuantumTrace_sum_factors a s)
  rw [leftQuantumTrace_projective_eq_zero (P := P.obj i) k nss (a.app (P.obj i)),
    map_zero, map_sum] at h
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Nat.coe_castRingHom, Pi.zero_apply,
    P.count_factors_of_split k split, map_nsmul, nsmul_eq_mul, map_mul, map_natCast,
    cartan] using h.symm

include split nss in
/-- A transformation which is invertible just at the tensor unit already
gives a nonzero column in the kernel. -/
theorem cartan_det_eq_zero [IsIso (a.app (𝟙_ C))] :
    ((P.cartan k).map (Nat.castRingHom k)).det = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨_, ?_, P.cartan_mulVec_leftQuantumTrace k split nss a⟩
  have := RingCategory.simpleUnit (C := C) k
  intro h
  have he := congrFun h (SimpleClass.of (𝟙_ C))
  have nz := leftQuantumTrace_unit_ne_zero (asIso (a.app (𝟙_ C)))
  apply nz
  apply (map_eq_zero_iff scalar (scalar).injective).mp
  change scalar (leftQuantumTrace (a.app (𝟙_ C))) = 0
  rw [← leftQuantumTrace_natural_iso a (SimpleClass.repOfIso (𝟙_ C))]
  exact he

end SimpleProjectiveCovers

/-- EGNO 6.6.1. The Cartan determinant vanishes in the ground field.
The natural isomorphism to the double dual need not be monoidal. -/
theorem FiniteTensorCategory.cartanDegenerate (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FiniteTensorCategory k C] :
    letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    letI := Fintype.ofFinite (SimpleClass C)
    let P := SimpleProjectiveCovers.choose k C
    (¬ ∀ X : C, IsFiniteSemisimple X) → Nonempty (𝟭 C ≅ doubleDual C) →
      ((P.cartan k).map (Nat.castRingHom k)).det = 0 := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  dsimp only
  rintro nss ⟨p⟩
  exact (SimpleProjectiveCovers.choose k C).cartan_det_eq_zero k
    (split_of_isAlgClosed C k) nss p.hom

end CatLib
