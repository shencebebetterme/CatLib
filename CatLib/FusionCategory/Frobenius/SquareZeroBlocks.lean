/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:05:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShortSpan
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Conjugation and square-zero subspaces of a braid image

The conjugation test for three strands in Ulrich Thiel's
`BraidingUniversality.Theorem` suggests looking for small invariant
subspaces of the operator algebra. For complete reducibility there is
a particularly simple obstruction. A nonzero radical gives a whole
subspace whose pairwise products vanish. One can select a vector in
that subspace supported on any chosen pair of spectral decompositions,
even for reducible mixed-label representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ShortSpan
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V)


private theorem last_power {A : Type*} [Ring A] [IsArtinianRing A]
    (h : Ring.jacobson A ≠ ⊥) :
    ∃ I : Ideal A, I.IsTwoSided ∧ I ≠ ⊥ ∧ ∀ x ∈ I, ∀ y ∈ I, x*y = 0 := by
  let J := Ring.jacobson A
  have ex : ∃ n : ℕ, J ^ (n+1) = ⊥ := by
    obtain ⟨n,hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    exact ⟨n, by rw [Submodule.pow_succ,show J ^ n = ⊥ from hn,Ideal.bot_mul]⟩
  let n := Nat.find ex
  have z : J^(n+1) = ⊥ := Nat.find_spec ex
  have pos : 0 < n := by
    by_contra! u
    rw [Nat.eq_zero_of_le_zero u,zero_add,Submodule.pow_one] at z
    exact h z
  have nz : J^n ≠ 0 := by
    intro e
    have t : n ≤ n-1 := Nat.find_min' ex (m := n-1) (by rwa [Nat.sub_add_cancel pos])
    omega
  refine ⟨J^n,inferInstance,nz,fun x hx y hy => ?_⟩
  have mem := Ideal.mul_mem_mul hx (Ideal.pow_le_self pos.ne' hy)
  rw [Submodule.pow_succ] at z
  rw [z] at mem
  exact (Submodule.mem_bot A).mp mem

/-- Independent stability on both sides gives stability by conjugation. -/
structure NullSpace (P : Submodule K (End K V)) : Prop where
  ne : P ≠ ⊥
  sub : P ≤ Submodule.span K (Set.range ρ)
  left : ∀ g, ∀ X ∈ P, ρ g * X ∈ P
  right : ∀ g, ∀ X ∈ P, X * ρ g ∈ P
  zero : ∀ X ∈ P, ∀ Y ∈ P, X * Y = 0

theorem obstruction (h : ¬ρ.IsSemisimpleRepresentation) :
    ∃ P, NullSpace ρ P := by
  let A := ρ.asAlgebraHom.range
  have : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  have ne : Ring.jacobson A ≠ ⊥ := by
    intro e
    have := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr e
    exact h (semisimple_of_image_semisimple ρ)
  obtain ⟨I,ts,nt,z⟩ := last_power ne
  let P := (I.restrictScalars K).map A.toSubmodule.subtype
  have m (g) : ρ g ∈ A.toSubmodule := by
    unfold A
    rw [image_eq_span_range]
    exact Submodule.subset_span (Set.mem_range_self _)
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · obtain ⟨x,hx,nx⟩ := I.ne_bot_iff.mp nt
    exact P.ne_bot_iff.mpr ⟨x.val,⟨x,hx,rfl⟩,fun e => nx (Subtype.ext e)⟩
  · rw [← image_eq_span_range]
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,I.mul_mem_left (⟨ρ g,m g⟩ : A) hx,rfl⟩
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,I.mul_mem_right (⟨ρ g,m g⟩ : A) hx,rfl⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact congrArg Subtype.val (z x hx y hy)

variable {ρ} {P : Submodule K (End K V)}

omit [FiniteDimensional K V] in
theorem NullSpace.conjugate (h : NullSpace ρ P) (g : G) {X : End K V} (m : X ∈ P) :
    ρ.linHom ρ g X ∈ P := h.left g _ (h.right g⁻¹ X m)

omit [FiniteDimensional K V] in
theorem NullSpace.sandwich (h : NullSpace ρ P) {X : End K V} (m : X ∈ P)
    (g : G) : X * ρ g * X = 0 :=
  h.zero _ (h.right g _ m) X m

theorem NullSpace.eigen [IsAlgClosed K] (h : NullSpace ρ P) (a b : G) :
    ∃ X ∈ P, X ≠ 0 ∧ (∃ z : K, ρ a * X = z • X) ∧ (∃ w : K, X * ρ b = w • X) := by
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr h.ne
  let L : End K P := (LinearMap.mulLeft K (ρ a)).restrict (h.left a)
  let R : End K P := (LinearMap.mulRight K (ρ b)).restrict (h.right b)
  obtain ⟨z,hz⟩ := L.exists_eigenvalue
  let Q := L.eigenspace z
  have : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr hz
  have f (y : P) (hy : y ∈ Q) : R y ∈ Q := by
    rw [End.mem_eigenspace_iff] at hy ⊢
    rw [← map_smul R,← hy]
    exact Subtype.ext (mul_assoc (ρ a) y.val (ρ b)).symm
  let T : End K Q := R.restrict f
  obtain ⟨w,hw⟩ := End.exists_eigenvalue (K := K) (V := Q) T
  obtain ⟨x,hx⟩ := hw.exists_hasEigenvector
  refine ⟨x.val.val,x.val.property,fun t => hx.2 (Subtype.ext (Subtype.ext t)),⟨z,?_⟩,⟨w,?_⟩⟩
  · exact congrArg Subtype.val ((End.mem_eigenspace_iff).mp x.property)
  exact congrArg (fun y : Q => y.val.val) hx.apply_eq_smul

omit [FiniteDimensional K V] in
theorem NullSpace.trace_zero (h : NullSpace ρ P) {X : End K V} (m : X ∈ P) :
    trace K V X = 0 := by
  have n : IsNilpotent X := ⟨2,by rw [sq,h.zero X m X m]⟩
  exact (isNilpotent_trace_of_isNilpotent n).eq_zero

theorem sandwich_vanish [CharZero K] (ss : ρ.IsSemisimpleRepresentation)
    {X : End K V} (m : X ∈ Submodule.span K (Set.range ρ))
    (zero : ∀ g, X * ρ g * X = 0) : X = 0 := by
  apply (semisimple_iff_trace_separates ρ).mp ss X m
  intro Y hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g,rfl⟩ := h
    have n : IsNilpotent (ρ g * X) := ⟨2,by rw [sq,mul_assoc,← mul_assoc X,zero,mul_zero]⟩
    exact (isNilpotent_trace_of_isNilpotent n).eq_zero
  | zero => rw [zero_mul,map_zero]
  | add _ _ _ _ u v => rw [add_mul,map_add,u,v,zero_add]
  | smul _ _ _ u => rw [smul_mul_assoc,map_smul,u,smul_zero]

end CatLib.Frobenius.ShortSpan
