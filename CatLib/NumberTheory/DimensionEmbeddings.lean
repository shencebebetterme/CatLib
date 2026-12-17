/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:23:31 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Complex automorphisms separating tuples that generate a number field -/

@[expose] public section
noncomputable section

namespace CatLib

open IntermediateField

/-- A tuple generating a number field of degree equal to its length has
as many distinct conjugate tuples as entries, including repeated values
within an individual tuple. -/
theorem separating_complex_automorphisms {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℂ)
    (full : Module.finrank ℚ (adjoin ℚ (Set.range a)) = Fintype.card ι) :
    ∃ τ : ι → (ℂ ≃ₐ[ℚ] ℂ), Function.Injective (fun i => (τ i) ∘ a) := by
  classical
  let A := algebraicClosure ℚ ℂ
  let L := adjoin ℚ (Set.range a)
  let : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (full ▸ Fintype.card_pos)
  have sub : L ≤ A := fun x hx =>
    mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x,hx⟩ : L)).map L.val)
  let B := IntermediateField.restrict sub
  let e := restrictAlgEquiv sub
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have deg : Module.finrank ℚ B = Fintype.card ι := e.toLinearEquiv.finrank_eq.symm.trans full
  let : FiniteDimensional ℚ B := FiniteDimensional.of_finrank_pos (deg ▸ Fintype.card_pos)
  let := Fintype.ofFinite (B →ₐ[ℚ] A)
  have card : Fintype.card (B →ₐ[ℚ] A) = Fintype.card ι := by
    rw [Fintype.card_eq_nat_card,← Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable,deg]
  let σ : ι ≃ (B →ₐ[ℚ] A) := (Fintype.equivOfCardEq card).symm
  let g (i : ι) := (σ i).liftNormal A
  let γ (i : ι) := AlgEquiv.ofBijective (g i) ((g i).normal_bijective ℚ A A)
  choose f hf using fun i => extend_algebraicNumbers_aut (γ i).toRingEquiv
  let τ (i : ι) := (f i).toRatAlgEquiv
  refine ⟨τ,?_⟩
  intro i j row
  have eq : (τ i).toAlgHom.comp L.val = (τ j).toAlgHom.comp L.val := by
    apply adjoin_algHom_ext ℚ
    rintro _ ⟨k,rfl⟩
    exact congrFun row k
  apply σ.injective
  ext x
  let y : L := ⟨x.val.val,(mem_restrict sub x.val).mp x.property⟩
  have eval (k : ι) : τ k y = ((σ k x : A) : ℂ) := by
    have h := hf k x.val
    change τ k y = ((g k (algebraMap B A x) : A) : ℂ) at h
    exact h.trans (congrArg Subtype.val (AlgHom.liftNormal_commutes (σ k) A x))
  exact (eval i).symm.trans ((DFunLike.congr_fun eq y).trans (eval j))

/-- If a square root of a rational number lies outside a number field,
one can change its sign by a complex automorphism fixing that field.
The extension is first made on the algebraic numbers. -/
theorem complex_aut_negating_quadratic (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (s : ℂ) (q : ℚ) (sq : s^2 = (q : ℂ)) (outside : s ∉ L) :
    ∃ γ : ℂ ≃ₐ[ℚ] ℂ, (∀ x ∈ L, γ x = x) ∧ γ s = -s := by
  let A := algebraicClosure ℚ ℂ
  have sub : L ≤ A := fun x hx =>
    mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x,hx⟩ : L)).map L.val)
  let B := IntermediateField.restrict sub
  have integral : IsIntegral ℚ s := ⟨Polynomial.X^2-Polynomial.C q,
    Polynomial.monic_X_pow_sub_C q (by decide),by simp [sq]⟩
  let t : A := ⟨s,mem_algebraicClosure_iff'.mpr integral⟩
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  have ht : t ∉ Set.range (algebraMap B A) := by
    rintro ⟨x,h⟩
    apply outside
    have he : (x.val.val : ℂ) = s := congrArg Subtype.val h
    rw [← he]
    exact (mem_restrict sub x.val).mp x.property
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at ht
  push Not at ht
  obtain ⟨f,hf⟩ := ht
  obtain ⟨g,hg⟩ := extend_algebraicNumbers_aut f.toRingEquiv
  let γ := g.toRatAlgEquiv
  refine ⟨γ,fun x hx => ?_,?_⟩
  · let y : A := ⟨x,sub hx⟩
    let z : B := ⟨y,(mem_restrict sub y).mpr hx⟩
    exact (hg y).trans (congrArg Subtype.val (f.commutes z))
  · have moved : γ s ≠ s := fun h => hf (Subtype.val_injective ((hg t).symm.trans h))
    have same : (γ s)^2 = s^2 := by rw [← map_pow,sq,map_ratCast]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp same).resolve_left moved

/-- The distinct conjugate tuples may be chosen while fixing this quadratic
element. A lift sending the square root to its negative is corrected by
composition with an automorphism fixing every coordinate of the tuple. -/
theorem separating_automorphisms_fixing_quadratic {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℂ) (full : Module.finrank ℚ (adjoin ℚ (Set.range a)) = Fintype.card ι)
    (s : ℂ) (q : ℚ) (sq : s^2 = (q : ℂ)) (outside : s ∉ adjoin ℚ (Set.range a)) :
    ∃ τ : ι → (ℂ ≃ₐ[ℚ] ℂ), Function.Injective (fun i => (τ i) ∘ a) ∧ ∀ i, τ i s = s := by
  classical
  let L := adjoin ℚ (Set.range a)
  let : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (full ▸ Fintype.card_pos)
  obtain ⟨γ,fix,neg⟩ := complex_aut_negating_quadratic L s q sq outside
  obtain ⟨σ,distinct⟩ := separating_complex_automorphisms a full
  let τ (i : ι) := if σ i s = s then σ i else γ.trans (σ i)
  have coords (i) : (τ i) ∘ a = (σ i) ∘ a := by
    funext j
    dsimp only [τ,Function.comp_apply]
    split <;> simp [fix _ (subset_adjoin ℚ _ (Set.mem_range_self j))]
  refine ⟨τ,fun i j h => distinct ((coords i).symm.trans (h.trans (coords j))),fun i => ?_⟩
  dsimp only [τ]
  split_ifs with h
  · exact h
  · have same : (σ i s)^2 = s^2 := by rw [← map_pow,sq,map_ratCast]
    simp [neg,(sq_eq_sq_iff_eq_or_eq_neg.mp same).resolve_left h]

end CatLib
