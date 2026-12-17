/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:04:52 +08:00
-/
module

public import CatLib.TwoCategory.Pairing.Fourier
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Orthogonal factorization of the pointed higher pairing

Choose a surface subgroup `K` and a particle subgroup `H`. Orthogonality
is across the two sorts, so the complementary pair is `(Hᗮ, Kᗮ)`.
The restricted pairing is nondegenerate precisely when both addition
maps from the proposed direct factors are isomorphisms. For a perfect
ambient pairing either addition map suffices. These equivalences concern
the labels and the framed pairing before semisimple completion.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing
variable {A P : Type*} [AddCommGroup A] [AddCommGroup P] (χ : Table A P)
  (K : AddSubgroup A) (H : AddSubgroup P)

/-- Restrict the surface and particle labels simultaneously. -/
def restrict : Table K H where
  toFun a := (χ a.val).compAddMonoidHom H.subtype
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

@[simp] theorem restrict_apply (a : K) (p : H) :
    restrict χ K H a p = χ a.val p.val := rfl

@[simp] theorem transpose_restrict :
    transpose (restrict χ K H) = restrict (transpose χ) H K := rfl

/-- Addition of a surface in the selected sector and a surface invisible to `H`. -/
def combine : K × centralizer χ H →+ A where
  toFun x := x.1.val + x.2.val
  map_zero' := by simp
  map_add' a b := by simp [add_add_add_comm]

@[simp] theorem combine_apply (x : K × centralizer χ H) :
    combine χ K H x = x.1.val + x.2.val := rfl

theorem combine_pair (x : K × centralizer χ H) (p : H) :
    χ (combine χ K H x) p.val = restrict χ K H x.1 p := by
  rw [combine_apply, map_add, AddChar.add_apply, x.2.property p.val p.property, mul_one]
  rfl

/-- Uniqueness of the decomposition amounts to separation of the
selected surface labels by the selected particles. -/
theorem combine_injective_iff :
    Function.Injective (combine χ K H) ↔ Function.Injective (restrict χ K H) := by
  constructor
  · intro h a b hab
    have hmem : a.val - b.val ∈ centralizer χ H := by
      intro p hp
      have e : χ a.val p = χ b.val p :=
        congrArg (fun ψ : AddChar H ℂ => ψ ⟨p,hp⟩) hab
      rw [map_sub, AddChar.sub_apply', e, div_self ((χ b.val).val_isUnit p).ne_zero]
    have eq : (a, (0 : centralizer χ H)) = (b, ⟨a.val - b.val, hmem⟩) := by
      apply h
      change a.val + 0 = b.val + (a.val - b.val)
      rw [add_zero, add_comm, sub_add_cancel]
    exact congrArg Prod.fst eq
  · intro h x y hxy
    have e : x.1 = y.1 := by
      apply h
      apply AddChar.ext
      intro p
      rw [← combine_pair, ← combine_pair, hxy]
    apply Prod.ext e
    apply Subtype.ext
    rw [combine_apply, combine_apply, e] at hxy
    exact add_left_cancel hxy

/-- The selected characters represent all restrictions from the ambient
surface group, providing the required decomposition. -/
theorem combine_surjective [Finite K] [Finite H] (h : Nondegenerate (restrict χ K H)) :
    Function.Surjective (combine χ K H) := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite H
  intro a
  obtain ⟨b,hb⟩ := (characterEquiv _ h).surjective ((χ a).compAddMonoidHom H.subtype)
  have hmem : a - b.val ∈ centralizer χ H := by
    intro p hp
    have e : χ b.val p = χ a p :=
      congrArg (fun ψ : AddChar H ℂ => ψ ⟨p,hp⟩) hb
    rw [map_sub, AddChar.sub_apply', e, div_self ((χ a).val_isUnit p).ne_zero]
  exact ⟨(b, ⟨a - b.val,hmem⟩), (add_comm _ _).trans (sub_add_cancel _ _)⟩

theorem combine_bijective [Finite K] [Finite H] (h : Nondegenerate (restrict χ K H)) :
    Function.Bijective (combine χ K H) :=
  ⟨(combine_injective_iff χ K H).mpr h.1, combine_surjective χ K H h⟩

/-- Two-sided orthogonal factorization. Only the chosen subgroups
need be finite, and the ambient pairing may have a radical. -/
theorem factorization_iff [Finite K] [Finite H] :
    Nondegenerate (restrict χ K H) ↔
      Function.Bijective (combine χ K H) ∧ Function.Bijective (combine (transpose χ) H K) :=
  ⟨fun h => ⟨combine_bijective χ K H h, combine_bijective (transpose χ) H K ⟨h.2,h.1⟩⟩,
    fun h => ⟨(combine_injective_iff χ K H).mp h.1.1,
      (combine_injective_iff (transpose χ) H K).mp h.2.1⟩⟩

/-- In a nondegenerate ambient pairing, splitting the surfaces alone
already forces nondegeneracy on both sides of the restricted pairing. -/
theorem factorization_iff_left [Finite K] [Finite H] (h : Nondegenerate χ) :
    Nondegenerate (restrict χ K H) ↔ Function.Bijective (combine χ K H) := by
  refine ⟨combine_bijective χ K H, fun e => ⟨(combine_injective_iff χ K H).mp e.1, ?_⟩⟩
  intro p q hpq
  apply Subtype.ext
  apply h.2
  apply AddChar.ext
  intro a
  obtain ⟨x,rfl⟩ := e.2 a
  rw [transpose_apply, transpose_apply, combine_pair, combine_pair]
  exact congrArg (fun ψ : AddChar K ℂ => ψ x.1) hpq

theorem factorization_iff_right [Finite K] [Finite H] (h : Nondegenerate χ) :
    Nondegenerate (restrict χ K H) ↔ Function.Bijective (combine (transpose χ) H K) := by
  rw [← factorization_iff_left _ _ _ ⟨h.2,h.1⟩]
  exact and_comm

/-- Given a proposed complement `D` of `K`, choose precisely those
particles which annihilate `D`. They detect `K` perfectly exactly when
`K` and `D` are complementary in the ambient group. -/
theorem restrict_annihilator_iff [Finite A] [Finite P] (h : Nondegenerate χ)
    (D : AddSubgroup A) :
    Nondegenerate (restrict χ K (centralizer (transpose χ) D)) ↔ K.IsComplement' D := by
  rw [factorization_iff_left χ K _ h]
  change K.IsComplement' (centralizer χ (centralizer (transpose χ) D)) ↔ _
  rw [doubleCentralizer χ h D]

/-- The complementary pairing on invisible surfaces and particles. -/
def complement : Table (centralizer χ H) (centralizer (transpose χ) K) :=
  restrict χ (centralizer χ H) (centralizer (transpose χ) K)

private theorem complement_injective [Finite K] [Finite H]
    (h : Nondegenerate χ) (s : Nondegenerate (restrict χ K H)) :
    Function.Injective (complement χ K H) := by
  intro a b hab
  apply Subtype.ext
  apply h.1
  apply AddChar.ext
  intro p
  obtain ⟨x,rfl⟩ := (factorization_iff χ K H).mp s |>.2.2 p
  have e : χ a.val x.2.val = χ b.val x.2.val :=
    congrArg (fun ψ : AddChar (centralizer (transpose χ) K) ℂ => ψ x.2) hab
  rw [combine_apply, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, e,
    a.property _ x.1.property, b.property _ x.1.property]

/-- When the ambient and selected pairings are nondegenerate, the
complementary pairing is nondegenerate as well. -/
theorem complement_nondegenerate [Finite K] [Finite H]
    (h : Nondegenerate χ) (s : Nondegenerate (restrict χ K H)) :
    Nondegenerate (complement χ K H) :=
  ⟨complement_injective χ K H h s,
    complement_injective (transpose χ) H K ⟨h.2,h.1⟩ ⟨s.2,s.1⟩⟩

theorem complement_iff [Finite A] [Finite P] (h : Nondegenerate χ) :
    Nondegenerate (complement χ K H) ↔ Nondegenerate (restrict χ K H) := by
  refine ⟨fun s => ?_, complement_nondegenerate χ K H h⟩
  have t := complement_nondegenerate χ (centralizer χ H) (centralizer (transpose χ) K) h s
  unfold complement at t
  have e : centralizer (transpose χ) (centralizer χ H) = H :=
    doubleCentralizer (transpose χ) ⟨h.2,h.1⟩ H
  rw [doubleCentralizer χ h K, e] at t
  exact t

/-- The surface group is the direct product of the chosen subgroup
and the annihilator of the chosen particle subgroup. -/
def surfaceEquiv [Finite K] [Finite H] (s : Nondegenerate (restrict χ K H)) :
    K × centralizer χ H ≃+ A :=
  AddEquiv.ofBijective _ (combine_bijective χ K H s)

/-- The product decomposition on particle labels, with the roles exchanged. -/
def particleEquiv [Finite K] [Finite H] (s : Nondegenerate (restrict χ K H)) :
    H × centralizer (transpose χ) K ≃+ P :=
  surfaceEquiv (transpose χ) H K ⟨s.2,s.1⟩

/-- The closed crossing splits into two independent closed crossings.
The mixed terms vanish by the two annihilator conditions. -/
theorem framedS_split (x : K × centralizer χ H) (y : H × centralizer (transpose χ) K) :
    framedS χ (combine χ K H x) (combine (transpose χ) H K y) =
      framedS (restrict χ K H) x.1 y.1 * framedS (complement χ K H) x.2 y.2 := by
  have e : χ x.1.val y.2.val = 1 := y.2.property _ x.1.property
  simp only [framedS_eq, combine_apply, map_add, AddChar.add_apply,
    AddChar.map_add_eq_mul, x.2.property _ y.1.property, e, mul_one, one_mul]
  rfl

/-- In the two additive product coordinates, the framed higher S-matrix
is the Kronecker product of the restricted and complementary matrices. -/
theorem matrix_kronecker [Finite K] [Finite H] (s : Nondegenerate (restrict χ K H)) :
    (matrix χ).submatrix (surfaceEquiv χ K H s) (particleEquiv χ K H s) =
      Matrix.kronecker (matrix (restrict χ K H)) (matrix (complement χ K H)) := by
  ext x y
  exact framedS_split χ K H x y

end CatLib.TwoCategory.Pairing
