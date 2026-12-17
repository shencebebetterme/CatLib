/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:14:36 +08:00
-/
module

public import CatLib.HopfAlgebra.WeightSpace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Ring

/-! # The maximal ideals seen by a coalgebra element

Each element of a cocommutative coalgebra only sees a finite-dimensional
commutative quotient of the convolution algebra. Over an algebraically closed
field every maximal ideal of this quotient comes from a grouplike, and some
intersection of powers of these ideals annihilates the element.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Coradical WithConv Coalgebra finiteRational
attribute [local instance] Coradical.regularModule Coradical.regularTower

variable {k H : Type*} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]
local notation "A" => WithConv (H →ₗ[k] k)

/-- A character factoring through a finite evaluation quotient is evaluation
at a grouplike, without any finite-dimensionality assumption on `H`. -/
theorem exists_groupLike_of_character (x : H) (χ : A →ₐ[k] k)
    (hχ : ∀ a ∈ evaluationIdeal k x, χ a = 0) :
    ∃ g : GroupLike k H, ∀ a : A, a.ofConv g.val = χ a := by
  obtain ⟨y, hy⟩ := exists_eval k x χ.toLinearMap hχ
  change ∀ a : A, a.ofConv y = χ a at hy
  refine ⟨⟨y, ?_⟩, hy⟩
  constructor
  · exact (hy 1).trans (map_one χ)
  · apply contract_ext
    intro f
    rw [contract_tmul]
    change toConv f • y = (toConv f).ofConv y • y
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro p
    change (toConv p).ofConv _ = 0
    rw [map_sub, eval_smul, map_smul, hy, hy, hy, map_mul, smul_eq_mul, mul_comm, sub_self]

/-- Evaluation ideals annihilate their defining vectors in the regular module. -/
theorem smul_eq_zero_of_mem_evaluationIdeal (x : H) {a : A} (ha : a ∈ evaluationIdeal k x) :
    a • x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff k _).mp
  intro p
  change (toConv p).ofConv _ = 0
  rw [eval_smul]
  simpa using ha (toConv p) 1

variable [Coalgebra.IsCocomm k H]

/-- Nilpotence of the radical in the finite quotient gives a common power
of its maximal ideals whose intersection annihilates `x`. -/
theorem exists_iInf_pow_le_evaluationIdeal (k : Type*) [Field k] {H : Type*}
    [AddCommGroup H] [Module k H] [Coalgebra k H] [IsCocomm k H] (x : H) :
    ∃ n : ℕ, (⨅ m : MaximalSpectrum (WithConv (H →ₗ[k] k) ⧸ evaluationIdeal k x),
      (m.asIdeal.comap (Ideal.Quotient.mk (evaluationIdeal k x))) ^ n) ≤ evaluationIdeal k x := by
  let B := WithConv (H →ₗ[k] k) ⧸ evaluationIdeal k x
  let : FiniteDimensional k B := finite_quotient k x
  let : IsArtinianRing B := IsArtinianRing.of_finite k B
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := B)
  rw [IsArtinianRing.nilradical_pow_eq_iInf] at hn
  refine ⟨n, fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  apply (Ideal.mem_bot (R := B)).mp
  change _ ∈ (0 : Ideal B)
  rw [← hn, Submodule.mem_iInf]
  exact fun m => Ideal.le_comap_pow (Ideal.Quotient.mk (evaluationIdeal k x)) n
    (K := m.asIdeal) ((Submodule.mem_iInf _).mp ha m)

variable [IsAlgClosed k]

/-- The inverse image of each maximal ideal of the finite quotient is
the vanishing ideal of a grouplike. -/
theorem exists_weightIdeal_comap (x : H) (m : MaximalSpectrum (A ⧸ evaluationIdeal k x)) :
    ∃ g : GroupLike k H, m.asIdeal.comap (Ideal.Quotient.mk (evaluationIdeal k x)) =
      weightIdeal g := by
  let B := A ⧸ evaluationIdeal k x
  let : FiniteDimensional k B := finite_quotient k x
  let e : (B ⧸ m.asIdeal) ≃ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  let p := Ideal.Quotient.mkₐ k (evaluationIdeal k x)
  let q := Ideal.Quotient.mkₐ k m.asIdeal
  let χ := e.toAlgHom.comp (q.comp p)
  have hχ (a : A) : χ a = 0 ↔ p a ∈ m.asIdeal := by
    change e (q (p a)) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨g, hg⟩ := exists_groupLike_of_character x χ (fun a ha => by
    rw [hχ, show p a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact m.asIdeal.zero_mem)
  exact ⟨g, Ideal.ext fun a => (hχ a).symm.trans (by rw [mem_weightIdeal, hg])⟩

end CatLib
