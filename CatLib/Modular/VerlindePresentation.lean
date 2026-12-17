/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:51:20 +08:00
-/
module

public import CatLib.Modular.AffineCharacters
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The alternating presentation of the Verlinde algebra

The kernel argument uses a spanning family in the classical algebra, a
basis indexed by the open alcove after evaluation, and the fundamental
domain dichotomy. The affine action need not preserve dominant weights.
-/

@[expose] public section
namespace CatLib.VerlindePresentation
open Module

section Lattice
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (κ : ℝ)
  {P : Submodule ℤ V} {W : Type*} [Group W] [Fintype W] [MulAction W P]
  (isom : ∀ (w : W) (x y : P), B (w • x : P) (w • y : P) = B x y)

include isom hs in
/-- Every normalized Weyl column, with its own parameter `μ`, is alternating
under the shifted affine action on the input weight. -/
theorem column_affine {ι : Type*} [Finite ι] (b : Basis ι ℝ V)
    (hn : B.Nondegenerate) (hP : P = B.dualSubmodule (Submodule.span ℤ (Set.range b)))
    (ε : W →* ℂ) (ρ μ x y : P) (w : W)
    (h : κ⁻¹ • (↑(y + ρ : P) - ↑(w • (x + ρ) : P) : V) ∈ Submodule.span ℤ (Set.range b)) :
    evalWeight B κ (y + ρ) (signedWeightSum ε μ) / evalWeight B κ ρ (signedWeightSum ε μ) =
      ε w * (evalWeight B κ (x + ρ) (signedWeightSum ε μ) /
        evalWeight B κ ρ (signedWeightSum ε μ)) := by
  have sign (g : W) : Finsupp.mapDomain (g⁻¹ • ·) (signedWeightSum ε μ) =
      ε g • signedWeightSum ε μ := by
    unfold signedWeightSum
    rw [Finsupp.mapDomain_finsetSum, Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun z => by
      simp [mul_smul, smul_eq_mul, ← map_mul]
  rw [evalWeight_affine B hs κ isom b hn hP ε _ sign w _ _ h, mul_div_assoc]

end Lattice

variable {Λ W I : Type*}

section Linear
variable {R A : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup A] [Module ℂ A]
    (V : Λ → R) (rel : W → Λ → Λ → Prop) (ε : W → ℂ)

/-- The *linear* span of the book's relations. The kernel theorem
implies that this span is already an ideal. -/
def relations : Submodule ℂ R :=
  Submodule.span ℂ {z | ∃ w x y, rel w x y ∧ z = V x - ε w • V y}

/-- Under affine alternation, every wall weight is killed by the linear
relations and every regular weight reduces to the open alcove. Thus the
map `π` is onto with exactly the prescribed kernel, even if the generating
weights are infinite. Only pairs of dominant weights occur in `rel`. -/
theorem linearPresentation (π : R →ₗ[ℂ] A) (a : I → Λ) (basis : Basis I ℂ A)
    (span : Submodule.span ℂ (Set.range V) = ⊤)
    (onAlcove : ∀ i, π (V (a i)) = basis i)
    (alternates : ∀ w x y, rel w x y → π (V x) = ε w • π (V y))
    (reduce : ∀ x, (∃ w i, rel w x (a i)) ∨ ∃ w, rel w x x ∧ ε w ≠ 1) :
    Function.Surjective π ∧ LinearMap.ker π = relations V rel ε := by
  let σ : A →ₗ[ℂ] R := basis.constr ℂ (fun i => V (a i))
  have comp : π.comp σ = LinearMap.id := by
    apply basis.ext
    intro i
    simp [σ, onAlcove]
  refine ⟨fun x => ⟨σ x, DFunLike.congr_fun comp x⟩, le_antisymm ?_ ?_⟩
  · let K := relations V rel ε
    let D : R →ₗ[ℂ] R := LinearMap.id - σ.comp π
    have basic (w : W) (x y : Λ) (h : rel w x y) : V x - ε w • V y ∈ K :=
      Submodule.subset_span ⟨w,x,y,h,rfl⟩
    have all : ⊤ ≤ K.comap D := by
      rw [← span, Submodule.span_le]
      rintro _ ⟨x,rfl⟩
      change V x - σ (π (V x)) ∈ K
      rcases reduce x with ⟨w,i,h⟩ | ⟨w,h,ne⟩
      · rw [alternates _ _ _ h, onAlcove, map_smul]
        simpa [σ] using basic w x (a i) h
      · have q : V x ∈ K := by
          have z := K.smul_mem (1 - ε w)⁻¹ (basic w x x h)
          have E : V x - ε w • V x = (1 - ε w) • V x := by rw [sub_smul, one_smul]
          rwa [E, inv_smul_smul₀ (sub_ne_zero.mpr ne.symm)] at z
        have zero : π (V x) = 0 := by
          apply (smul_right_injective A (sub_ne_zero.mpr ne.symm))
          dsimp only
          rw [smul_zero, sub_smul, one_smul, sub_eq_zero]
          exact alternates _ _ _ h
        rwa [zero, map_zero, sub_zero]
    intro x hx
    have z : x - σ (π x) ∈ K := all (show x ∈ (⊤ : Submodule ℂ R) from Submodule.mem_top)
    change π x = 0 at hx
    rwa [hx, map_zero, sub_zero] at z
  · rw [relations, Submodule.span_le]
    rintro _ ⟨w,x,y,h,rfl⟩
    change π (V x - ε w • V y) = 0
    rw [map_sub, map_smul, alternates _ _ _ h, sub_self]

end Linear

variable {R A : Type*} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (V : Λ → R) (rel : W → Λ → Λ → Prop) (ε : W → ℂ)

/-- Algebra version of the alternating presentation. In particular, the
linear span of the relations is closed under multiplication by any element. -/
theorem presentation (π : R →ₐ[ℂ] A) (a : I → Λ) (basis : Basis I ℂ A)
    (span : Submodule.span ℂ (Set.range V) = ⊤)
    (onAlcove : ∀ i, π (V (a i)) = basis i)
    (alternates : ∀ w x y, rel w x y → π (V x) = ε w • π (V y))
    (reduce : ∀ x, (∃ w i, rel w x (a i)) ∨ ∃ w, rel w x x ∧ ε w ≠ 1) :
    Function.Surjective π ∧ LinearMap.ker π.toLinearMap = relations V rel ε :=
  linearPresentation V rel ε π.toLinearMap a basis span onAlcove alternates reduce

/-- The first isomorphism theorem packages the presentation as an algebra
equivalence. The carrier of the ideal is exactly the linear span above. -/
theorem quotient (π : R →ₐ[ℂ] A) (a : I → Λ) (basis : Basis I ℂ A)
    (span : Submodule.span ℂ (Set.range V) = ⊤)
    (onAlcove : ∀ i, π (V (a i)) = basis i)
    (alternates : ∀ w x y, rel w x y → π (V x) = ε w • π (V y))
    (reduce : ∀ x, (∃ w i, rel w x (a i)) ∨ ∃ w, rel w x x ∧ ε w ≠ 1) :
    ∃ J : Ideal R, (∀ x, x ∈ J ↔ x ∈ relations V rel ε) ∧
      ∃ e : (R ⧸ J) ≃ₐ[ℂ] A, ∀ x, e (Ideal.Quotient.mk J x) = π x := by
  obtain ⟨onto, ker⟩ := presentation V rel ε π a basis span onAlcove alternates reduce
  refine ⟨RingHom.ker π, ?_, Ideal.quotientKerAlgEquivOfSurjective onto, fun x => rfl⟩
  intro x
  rw [← ker]
  rfl

/-- Type A₁. With `κ = k + 2` the shifted affine orbit is found by reducing
`n + 1` modulo `2κ`. The wall cases are fixed by a negative reflection. -/
theorem rankOne_reduce (k n : ℕ) :
    (∃ (i : Fin (k+1)) (s : ℤ), (s = 1 ∨ s = -1) ∧
      (n:ℤ)+1 ≡ s * (i.val+1 : ℤ) [ZMOD (2*(k+2))]) ∨
    ((n:ℤ)+1 ≡ -((n:ℤ)+1) [ZMOD (2*(k+2))]) := by
  let m := (2*((k:ℤ)+2))
  let r := ((n:ℤ)+1)%m
  have hm : 0 < m := by unfold m; omega
  have hr : 0 ≤ r := Int.emod_nonneg _ hm.ne'
  have hl : r < m := Int.emod_lt_of_pos _ hm
  have eq : ((n:ℤ)+1) ≡ r [ZMOD m] := (Int.mod_modEq _ _).symm
  by_cases h : r = 0 ∨ r = (k:ℤ)+2
  · right
    apply eq.trans
    refine Int.ModEq.trans ?_ eq.symm.neg
    rw [Int.modEq_iff_dvd]
    rcases h with h|h
    · rw [h]; simp
    · exact ⟨-1, by unfold m; omega⟩
  left
  by_cases he : r < (k:ℤ) + 2
  · refine ⟨⟨(r-1).toNat, by omega⟩, 1, Or.inl rfl, ?_⟩
    convert eq using 1
    simp only [one_mul]
    omega
  · refine ⟨⟨(m-r-1).toNat, by unfold m at *; omega⟩, -1, Or.inr rfl, eq.trans ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by simp only [neg_one_mul, mul_neg, mul_one]; unfold m at *; omega⟩

end CatLib.VerlindePresentation
