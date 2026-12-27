/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.FiniteTrace.Minimal
public import Mathlib.LinearAlgebra.Dimension.Basic

@[expose] public section
namespace CatLib.FiniteTrace

open Module
open scoped ComplexConjugate
noncomputable section

section Corner

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The adjoint carries `p * A * q` onto `q * A * p`, so both have the same dimension. -/
theorem finrank_corner_comm {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    finrank ℂ (corner p q) = finrank ℂ (corner q p) := by
  have key : ∀ {a b : A}, IsStarProjection a → IsStarProjection b → ∀ {x : A},
      x ∈ corner a b → star x ∈ corner b a := by
    intro a b ha hb x hx
    obtain ⟨y, rfl⟩ := mem_corner.1 hx
    refine mem_corner.2 ⟨star y, ?_⟩
    rw [star_mul, star_mul, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq, mul_assoc]
  let j : corner p q ≃+ corner q p :=
    { toFun := fun x => ⟨star (x : A), key hp hq x.2⟩
      invFun := fun x => ⟨star (x : A), key hq hp x.2⟩
      left_inv := fun x => Subtype.ext (star_star _)
      right_inv := fun x => Subtype.ext (star_star _)
      map_add' := fun x y => Subtype.ext (star_add _ _) }
  have h := rank_eq_of_equiv_equiv (i := (starRingEnd ℂ : ℂ → ℂ)) j
    (Function.Involutive.bijective fun c => Complex.conj_conj c)
    fun c x => Subtype.ext (star_smul c (x : A))
  simp only [finrank, h]

variable [FiniteDimensional ℂ A] {τ : A →ₗ[ℂ] ℂ}

omit [StarModule ℂ A] in
/-- Replacing projections by equivalent ones does not change the dimension of the space between
them. -/
theorem IsPosTrace.finrank_corner_congr (hτ : IsPosTrace τ) {p p' q q' : A}
    (hp : IsStarProjection p) (hp' : IsStarProjection p') (hq : IsStarProjection q)
    (hq' : IsStarProjection q') (h : ProjEquiv p p') (h' : ProjEquiv q q') :
    finrank ℂ (corner p q) = finrank ℂ (corner p' q') := by
  have key : ∀ {a a' b b' : A}, IsStarProjection a → IsStarProjection a' → IsStarProjection b →
      IsStarProjection b' → ProjEquiv a a' → ProjEquiv b b' →
      finrank ℂ (corner a b) ≤ finrank ℂ (corner a' b') := by
    intro a a' b b' ha ha' hb hb' ⟨v, hv, hv'⟩ ⟨u, hu, hu'⟩
    have hav : a' * v = v := hτ.mul_eq_self_left ha' hv'
    have hbu : star u * b' = star u := by
      have := congrArg star (hτ.mul_eq_self_left hb' hu')
      rwa [star_mul, hb'.isSelfAdjoint.star_eq] at this
    let f : corner a b →ₗ[ℂ] corner a' b' :=
      (LinearMap.mulLeft ℂ v ∘ₗ LinearMap.mulRight ℂ (star u) ∘ₗ
        (corner a b).subtype).codRestrict _ fun x => by
          refine mem_corner.2 ⟨v * (x : A) * star u, ?_⟩
          simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
            Submodule.subtype_apply, ← mul_assoc, hav]
          rw [mul_assoc (v * (x : A)), hbu]
    refine LinearMap.finrank_le_finrank_of_injective (f := f)
      ((injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext ?_)
    have h0 : v * ((x : A) * star u) = 0 := congrArg Subtype.val hx
    obtain ⟨hax, hxb⟩ := (mem_corner_iff ha.isIdempotentElem hb.isIdempotentElem).1 x.2
    calc (x : A) = star v * v * (x : A) * (star u * u) := by rw [hv, hu, hax, hxb]
      _ = star v * (v * ((x : A) * star u)) * u := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  exact le_antisymm (key hp hp' hq hq' h h') (key hp' hp hq' hq h.symm h'.symm)

end Corner

end
end CatLib.FiniteTrace
