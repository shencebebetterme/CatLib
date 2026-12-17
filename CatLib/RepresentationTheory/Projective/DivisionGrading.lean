/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:19:31 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Nondegenerate

/-! # A twisted basis from one-dimensional homogeneous components

A group grading of a simple algebra with one-dimensional supported
components and nonzero products gives a nondegenerate multiplier on
its support. The application is to the algebra of self-intertwiners of a
coinduced projective representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open Module

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

variable {k Q B : Type*} [Field k] [Group Q] [Fintype Q] [Ring B] [Algebra k B]

/-- A grading by lines in which products of homogeneous nonzero elements
do not vanish. The projections witness the direct sum decomposition. -/
structure DivisionGrading (k Q B : Type*) [Field k] [Group Q] [Fintype Q] [Ring B]
    [Algebra k B] where
  grade : Q → B → Prop
  part : Q → End k B
  part_mem : ∀ i x, grade i (part i x)
  total : ∀ x, ∑ i, part i x = x
  same : ∀ {i x}, grade i x → part i x = x
  other : ∀ {i j x}, grade i x → i ≠ j → part j x = 0
  unit : grade 1 1
  prod : ∀ {i j x y}, grade i x → grade j y → x ≠ 0 → y ≠ 0 →
    grade (i*j) (x*y) ∧ x*y ≠ 0
  line : ∀ {i x y}, grade i x → grade i y → x ≠ 0 → ∃ r : k, y = r • x

namespace DivisionGrading
variable [Nontrivial B] (D : DivisionGrading k Q B)

/-- The supported degrees form a submonoid. -/
def degrees : Submonoid Q where
  carrier := {i | ∃ x, D.grade i x ∧ x ≠ 0}
  one_mem' := ⟨1, D.unit, one_ne_zero⟩
  mul_mem' := by
    rintro i j ⟨x, hx, nx⟩ ⟨y, hy, ny⟩
    exact ⟨x*y, D.prod hx hy nx ny⟩

/-- In a finite grading group the supported degrees form a subgroup. -/
def support : Subgroup Q where
  __ := D.degrees
  inv_mem' := by
    intro a ha
    change a⁻¹ ∈ D.degrees
    rw [← one_mul a⁻¹, ← pow_one a, ← pow_orderOf_eq_one a, ← pow_sub a (orderOf_pos a)]
    exact D.degrees.pow_mem ha _

/-- Choose representatives normalized at degree one. -/
theorem representatives :
    ∃ b : D.support → B, b 1 = 1 ∧ ∀ i, D.grade i.val (b i) ∧ b i ≠ 0 := by
  classical
  have h (i : D.support) : ∃ x, D.grade i.val x ∧ x ≠ 0 := i.property
  choose a ha using h
  refine ⟨fun i => if i = 1 then 1 else a i, by simp, fun i => ?_⟩
  dsimp only
  split
  · subst i
    exact ⟨D.unit, one_ne_zero⟩
  · exact ha i

variable (b : D.support → B) (hb : ∀ i, D.grade i.val (b i) ∧ b i ≠ 0)
include hb

/-- One nonzero vector per supported degree is automatically a basis. -/
def basis (hb : ∀ i, D.grade i.val (b i) ∧ b i ≠ 0) : Basis D.support k B := by
  classical
  refine Basis.mk (v := b) ?_ ?_
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hi := congrArg (D.part i.val) hc
    rw [map_sum, map_zero, Finset.sum_eq_single i] at hi
    · rw [map_smul, D.same (hb i).1] at hi
      exact (smul_eq_zero.mp hi).resolve_right (hb i).2
    · intro j _ hji
      rw [map_smul, D.other (hb j).1 (mt Subtype.ext hji), smul_zero]
    · simp
  · intro x _
    rw [← D.total x]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi : D.part i x = 0
    · rw [hi]; exact Submodule.zero_mem _
    let j : D.support := ⟨i, D.part i x, D.part_mem i x, hi⟩
    obtain ⟨r, hr⟩ := D.line (hb j).1 (D.part_mem i x) (hb j).2
    rw [hr]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

theorem basis_apply (i : D.support) : D.basis b hb i = b i := by
  simp [basis]

omit hb in
/-- The order of the support is the dimension of the algebra. -/
theorem card_support : Nat.card D.support = finrank k B := by
  obtain ⟨a, _, ha⟩ := D.representatives
  exact (finrank_eq_nat_card_basis (D.basis a ha)).symm

omit hb in
/-- A simple algebra with a division grading has support of central type. -/
theorem centralType [IsSimpleRing B] : IsCentralType k D.support := by
  classical
  obtain ⟨a, ha, H⟩ := D.representatives
  have ex (i j : D.support) : ∃ r : kˣ, a i * a j = (r : k) • a (i*j) := by
    obtain ⟨hm, hn⟩ := D.prod (H i).1 (H j).1 (H i).2 (H j).2
    obtain ⟨r, hr⟩ := D.line (H (i*j)).1 hm (H (i*j)).2
    have nz : r ≠ 0 := by rintro rfl; rw [zero_smul] at hr; exact hn hr
    exact ⟨Units.mk0 r nz, hr⟩
  choose ψ hψ using ex
  have hc : IsSubgroupAlgebraCochain (fun _ _ _ => 1) D.support ψ := by
    intro i j l
    rw [one_mul]
    have eq := mul_assoc (a i) (a j) (a l)
    rw [hψ, smul_mul_assoc, hψ, hψ j l, mul_smul_comm, hψ, smul_smul, smul_smul,
      mul_assoc i j l] at eq
    exact Units.ext (smul_left_injective k (H _).2 eq)
  have h1 : ψ 1 1 = 1 := by
    apply Units.ext
    apply smul_left_injective k (one_ne_zero : (1 : B) ≠ 0)
    simpa [ha] using (hψ 1 1).symm
  apply (isCentralType_iff k D.support).mpr
  refine ⟨ψ, hc, h1, ?_⟩
  let f := (ProjectiveRep.basis hc h1).equiv (D.basis a H) (Equiv.refl _)
  let L := f.toLinearMap
  have map (i) : L (ProjectiveRep.basis hc h1 i) = a i := by simp [L, f, D.basis_apply]
  have one : L 1 = 1 := by simpa [ha] using map 1
  have mul (x y) : L (x*y) = L x * L y := by
    let c := ProjectiveRep.basis hc h1
    rw [← c.sum_repr x, ← c.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
      map_smul, c, basis_mul, map, hψ]
  let e := AlgEquiv.ofBijective (AlgHom.ofLinearMap L one mul) f.bijective
  exact IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance

end DivisionGrading
end CatLib.ProjectiveRep
