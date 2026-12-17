/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:27:50 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CosetGrading
public import CatLib.RepresentationTheory.Projective.DivisionGrading
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Schur's lemma for homogeneous self-intertwiners

In a coinduction from an irreducible projective action, a nonzero
homogeneous self-intertwiner is injective. Indeed, one nonzero value of
a function in its kernel generates the full fibre over the identity.
Equivariance then fills every fibre. The eigenvalue argument makes
each supported degree one-dimensional over an algebraically closed field.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep.Clifford

open Module
open scoped Classical
attribute [local instance] commutantRing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 70000

variable {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
  {N : Subgroup G} [N.Normal] {ψ : G → G → kˣ} {ρ : N → End k M}
  {hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ)}

local notation "W" => coinduced ψ ρ
local notation "π" => QuotientGroup.mk' N
local notation "R" => coinducedShift ρ hc
local notation "B" => commutant (R)

/-- Values at the identity of all functions in the kernel. -/
def kernelValues (A : B) : Submodule k M where
  carrier := {v | ∃ f : W, A.val f = 0 ∧ f.val 1 = v}
  zero_mem' := ⟨0, map_zero _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f+g, by rw [map_add, hf, hg, add_zero], rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, by rw [map_smul, hf, smul_zero], rfl⟩

omit [N.Normal] in
theorem shift_one (x : G) (f : W) : (R x f).val 1 = f.val x := by
  change (ψ 1 x : k) • f.val (1*x) = _
  simp [hc.left_unit ()]

omit [N.Normal] in
theorem kernelValues_mem (A : B) {f : W} (hf : A.val f = 0) (x : G) :
    f.val x ∈ kernelValues A :=
  ⟨R x f, by rw [← mem_commutant.mp A.property, hf, map_zero], shift_one _ _⟩

omit [N.Normal] in
theorem kernelValues_stable (A : B) {v : M} (hv : v ∈ kernelValues A) (a : N) :
    ρ a v ∈ kernelValues A := by
  obtain ⟨f, hf, rfl⟩ := hv
  rw [f.property a]
  exact (kernelValues A).smul_mem _ (kernelValues_mem A hf _)

theorem cut_one_eq {f g : W} (h : f.val 1 = g.val 1) : cut 1 f = cut 1 g := by
  ext x
  rw [cut_apply, cut_apply]
  split
  next e =>
    let a : N := ⟨x, (QuotientGroup.eq_one_iff _).mp e⟩
    have ha := congrArg (ρ a) h
    rw [f.property, g.property, mul_one] at ha
    exact smul_right_injective _ (ψ _ _).ne_zero ha
  · rfl

theorem zero_of_kernelValues_top {A : B} {q : G ⧸ N} (hg : grade q A)
    (h : kernelValues A = ⊤) : A = 0 := by
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective N q
  have van (g : W) : (A.val g).val y = 0 := by
    have hm : g.val 1 ∈ kernelValues A := h.symm ▸ Submodule.mem_top
    obtain ⟨f, hf, he⟩ := hm
    have hz : cut q (A.val g) = 0 := by
      rw [hg, inv_mul_cancel, ← cut_one_eq he, ← inv_mul_cancel q, ← hg, hf, map_zero]
    have e := congrArg (fun f : W => f.val y) hz
    simpa [cut_apply, hy] using e
  apply Subtype.ext
  ext f x
  have h0 := van (R (y⁻¹*x) f)
  rw [← mem_commutant.mp A.property] at h0
  change (ψ y (y⁻¹*x) : k) • (A.val f).val (y*(y⁻¹*x)) = 0 at h0
  rw [mul_inv_cancel_left] at h0
  exact (smul_eq_zero.mp h0).resolve_left (ψ _ _).ne_zero

variable (irr : ∀ U : Submodule k M, (∀ v ∈ U, ∀ a, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤)
include irr

/-- Schur's argument for the coset grading. -/
theorem injective_of_grade {q : G ⧸ N} {A : B} (hg : grade q A) (hn : A ≠ 0) :
    Function.Injective A.val := by
  have he : kernelValues A = ⊥ :=
    (irr _ (fun _ hv => kernelValues_stable A hv)).resolve_right
      (fun h => hn (zero_of_kernelValues_top hg h))
  apply (injective_iff_map_eq_zero A.val).mpr
  intro f hf
  ext x
  have hm := kernelValues_mem A hf x
  rw [he] at hm
  exact hm

variable [IsAlgClosed k] [Finite G] [FiniteDimensional k M] [nw : Nontrivial (coinduced ψ ρ)]

/-- Two endomorphisms of the same degree are proportional. -/
theorem proportional_of_grade {q : G ⧸ N} {A D : B} (h : grade q A) (l : grade q D)
    (nz : A ≠ 0) : ∃ c : k, D = c • A := by
  let e := LinearEquiv.ofInjectiveEndo A.val (injective_of_grade irr h nz)
  let T : End k (W) := e.symm.toLinearMap.comp D.val
  obtain ⟨c, hev⟩ := T.exists_eigenvalue
  obtain ⟨f, hf, nf⟩ := hev.exists_hasEigenvector
  have eq : D.val f = c • A.val f := by
    have hf' : e.symm (D.val f) = c • f := End.mem_eigenspace_iff.mp hf
    change D.val f = c • e f
    exact e.symm.injective (by rw [map_smul, hf', e.symm_apply_apply])
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra ne
  have hgrade : grade q (D - c • A) := by
    intro r g
    change cut r (D.val g - c • A.val g) = D.val _ - c • A.val _
    rw [map_sub, map_smul, l r g, h r g]
  apply nf
  apply injective_of_grade irr hgrade ne
  change D.val f - c • A.val f = D.val 0 - c • A.val 0
  simp [eq]

omit irr [IsAlgClosed k] [Finite G] [FiniteDimensional k M] nw in
theorem grade_one : grade (N := N) (ρ := ρ) (hc := hc) 1 1 := by
  intro s f
  change cut s f = cut (1⁻¹*s) f
  simp

/-- The algebra of self-intertwiners is graded by lines. -/
def divisionGrading [Fintype (G ⧸ N)]
    (irr : ∀ U : Submodule k M, (∀ v ∈ U, ∀ a, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤) :
    DivisionGrading k (G ⧸ N) (commutant (coinducedShift ρ hc)) where
  grade := grade
  part := part
  part_mem := part_mem
  total := part_total
  same h := by simp [part_grade h]
  other h ne := by simp [part_grade h, ne]
  unit := grade_one
  prod := by
    intro i j A D hi hj ni nj
    refine ⟨grade_mul hi hj, fun eq => nj ?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    apply injective_of_grade irr hi ni
    change (A*D).val f = A.val 0
    rw [eq, map_zero]
    rfl
  line := proportional_of_grade irr

end CatLib.ProjectiveRep.Clifford
