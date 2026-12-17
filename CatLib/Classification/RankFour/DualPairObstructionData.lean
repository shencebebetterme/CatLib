/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:25:43 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairRow
public import CatLib.Classification.RankThree.Quadratic.QuadraticEmbeddings

/-! # Quadratic codegree data for the signed dual-pair obstruction -/

@[expose] public section
noncomputable section
open IntermediateField
open scoped Classical IntermediateField
namespace CatLib.RankFour

/-- The simultaneous ordinary and signed quadratic rows. The integrality
statements come from the transfer projectors of the genuine spherical cover. -/
structure DualPairQuadraticWitness where
  O : PairForm
  S : PairForm
  o : O.RealRow
  s : S.RealRow
  L : IntermediateField ℚ ℂ
  degree : Module.finrank ℚ L = 2
  ordinaryField : L = adjoin ℚ {(o.v:ℂ),(o.w:ℂ)}
  signedField : L = adjoin ℚ {(s.v:ℂ),(s.w:ℂ)}
  σ : ℂ ≃+* ℂ
  moved : σ (o.mass:ℂ) ≠ (o.mass:ℂ)
  traceNorm : ∀ z : L,
    ((Algebra.trace ℚ L z : ℚ):ℂ) = (z:ℂ)+σ (z:ℂ) ∧
    ((Algebra.norm ℚ z : ℚ):ℂ) = (z:ℂ)*σ (z:ℂ)
  ordinaryPositive : 0 < o.v ∧ 0 < o.w
  signedPositive : 0 < s.v ∧ 0 < s.w
  rankBound : 4 ≤ o.mass
  codegreeBound : (O.g:ℝ) ≤ o.mass
  strict : ∀ r : S.RealRow, r.mass < o.mass
  integralD : IsIntegral ℤ (o.mass:ℂ)
  integralV : IsIntegral ℤ (s.v:ℂ)
  integralW : IsIntegral ℤ (s.w:ℂ)
  quotient : IsIntegral ℤ ((s.mass:ℂ)/(o.mass:ℂ))
  mixed : IsIntegral ℤ ((s.mass:ℂ)/σ (o.mass:ℂ))
  repeated : IsIntegral ℤ ((s.mass:ℂ)/(S.g:ℂ))
  traceParity : (S.e-S.f) ≡ O.e-O.f [ZMOD 2]
  selfParity : (S.c-S.d) ≡ O.c-O.d [ZMOD 2]

namespace DualPairQuadraticWitness
variable (Q : DualPairQuadraticWitness)

theorem ordinary_v_mem : (Q.o.v:ℂ) ∈ Q.L := Q.ordinaryField ▸ subset_adjoin ℚ _ (by simp)
theorem ordinary_w_mem : (Q.o.w:ℂ) ∈ Q.L := Q.ordinaryField ▸ subset_adjoin ℚ _ (by simp)
theorem signed_v_mem : (Q.s.v:ℂ) ∈ Q.L := Q.signedField ▸ subset_adjoin ℚ _ (by simp)
theorem signed_w_mem : (Q.s.w:ℂ) ∈ Q.L := Q.signedField ▸ subset_adjoin ℚ _ (by simp)
theorem D_mem : (Q.o.mass:ℂ) ∈ Q.L := Q.o.mass_mem Q.L Q.ordinary_v_mem Q.ordinary_w_mem

theorem conjugate_mem {z : ℂ} (hz : z ∈ Q.L) : Q.σ z ∈ Q.L := by
  let t := Algebra.trace ℚ Q.L (⟨z,hz⟩:Q.L)
  have tr : (t:ℂ) = z+Q.σ z := (Q.traceNorm ⟨z,hz⟩).1
  rw [show Q.σ z = (t:ℂ)-z by linear_combination -tr]
  exact Q.L.sub_mem (Q.L.algebraMap_mem t) hz

theorem conjugate_twice {z : ℂ} (hz : z ∈ Q.L) : Q.σ (Q.σ z) = z := by
  let t := Algebra.trace ℚ Q.L (⟨z,hz⟩:Q.L)
  have tr : (t:ℂ) = z+Q.σ z := (Q.traceNorm ⟨z,hz⟩).1
  have tr' := congrArg Q.σ tr
  rw [map_ratCast,map_add,tr] at tr'
  linear_combination -tr'

theorem integers {z z' : ℝ} (hz : (z:ℂ) ∈ Q.L) (hi : IsIntegral ℤ (z:ℂ))
    (eq : Q.σ (z:ℂ)=(z':ℂ)) : ∃ a b : ℤ, (a:ℝ)=z+z' ∧ (b:ℝ)=z*z' := by
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank ℚ Q.L by rw [Q.degree]; decide)
  obtain ⟨a,b,t,n⟩ := RankThree.quadratic_trace_norm_integers Q.L Q.traceNorm hz hi
  rw [eq] at t n
  exact ⟨a,b,by exact_mod_cast t,by exact_mod_cast n⟩

/-- Choose the embedding with the larger signed global dimension. All
mixed quotients remain integral because duality fixes the Perron row. -/
theorem oriented : ∃ r : Q.S.RealRow, let r' := r.gal Q.σ
    r'.mass ≤ r.mass ∧ (r.v:ℂ) ∈ Q.L ∧ (r.w:ℂ) ∈ Q.L ∧
    r.v ≠ 0 ∧ r.w ≠ 0 ∧ IsIntegral ℤ (r.v:ℂ) ∧ IsIntegral ℤ (r.w:ℂ) ∧
    (r.v ≠ r'.v ∨ r.w ≠ r'.w) ∧
    IsIntegral ℤ ((r.mass:ℂ)/(Q.o.mass:ℂ)) ∧ IsIntegral ℤ ((r.mass:ℂ)/(Q.S.g:ℂ)) := by
  let r := Q.s
  let u := r.gal Q.σ
  have moved := r.moved_coordinates Q.L Q.σ Q.signedField Q.D_mem Q.moved
  by_cases h : u.mass ≤ r.mass
  · exact ⟨r,h,Q.signed_v_mem,Q.signed_w_mem,Q.signedPositive.1.ne',Q.signedPositive.2.ne',Q.integralV,Q.integralW,moved,Q.quotient,Q.repeated⟩
  · have eqv : (u.gal Q.σ).v = r.v := by
      apply Complex.ofReal_injective
      rw [u.gal_v, show (u.v:ℂ)=_ from r.gal_v Q.σ,Q.conjugate_twice Q.signed_v_mem]
    have eqw : (u.gal Q.σ).w = r.w := by
      apply Complex.ofReal_injective
      rw [u.gal_w, show (u.w:ℂ)=_ from r.gal_w Q.σ,Q.conjugate_twice Q.signed_w_mem]
    have nz {v : ℝ} (x : ℝ) (pv : 0 < v) (eq : (x:ℂ)=Q.σ (v:ℂ)) : x ≠ 0 := by
      intro e
      rw [e,Complex.ofReal_zero] at eq
      exact (by exact_mod_cast pv.ne' : (v:ℂ) ≠ 0) (Q.σ.injective (eq.symm.trans Q.σ.map_zero.symm))
    refine ⟨u,?_,?_,?_,nz u.v Q.signedPositive.1 (r.gal_v Q.σ),nz u.w Q.signedPositive.2 (r.gal_w Q.σ),?_,?_,?_,?_,?_⟩
    · change 1+(u.gal Q.σ).v^2+2*(u.gal Q.σ).w^2 ≤ _
      rw [eqv,eqw]
      exact (lt_of_not_ge h).le
    · rw [show (u.v:ℂ)=_ from r.gal_v Q.σ]; exact Q.conjugate_mem Q.signed_v_mem
    · rw [show (u.w:ℂ)=_ from r.gal_w Q.σ]; exact Q.conjugate_mem Q.signed_w_mem
    · rw [show (u.v:ℂ)=_ from r.gal_v Q.σ]; exact Q.integralV.map Q.σ.toRingHom.toIntAlgHom
    · rw [show (u.w:ℂ)=_ from r.gal_w Q.σ]; exact Q.integralW.map Q.σ.toRingHom.toIntAlgHom
    · rw [eqv,eqw]
      exact moved.imp Ne.symm Ne.symm
    · have hi := Q.mixed.map Q.σ.toRingHom.toIntAlgHom
      change IsIntegral ℤ (Q.σ (_/_)) at hi
      rw [map_div₀,Q.conjugate_twice Q.D_mem,←r.gal_mass] at hi
      exact hi
    · have hi := Q.repeated.map Q.σ.toRingHom.toIntAlgHom
      change IsIntegral ℤ (Q.σ (_/_)) at hi
      rw [map_div₀,map_intCast,←r.gal_mass] at hi
      exact hi

end DualPairQuadraticWitness
end CatLib.RankFour
