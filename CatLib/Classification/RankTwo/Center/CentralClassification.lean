/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Braided.Fusion

public import CatLib.Classification.RankTwo.Center.InductionGram
public import CatLib.Classification.RankTwo.Obstructions
public import CatLib.FusionCategory.Center.Trace

/-! # Excluding the higher rank-two coefficients by central induction

[Palcoux, §3](https://hexagonmath.org/2611.00641v1). The categorical reduction uses a
linear, faithful tensor functor with right adjoint. Its inputs are the induction
isomorphism, preservation of dimension, and the twist identities on induced objects.
-/

@[expose] public section
open CatLib.FusionCenter

namespace CatLib.RankTwo

private theorem split_column {I : Type*} (c : I → ℕ × ℕ) {s : Multiset I} {p : ℕ × ℕ}
    {t : Multiset (ℕ × ℕ)} (h : s.map c = p ::ₘ t) :
    ∃ i r, c i = p ∧ s = i ::ₘ r ∧ r.map c = t := by
  classical
  obtain ⟨i, hi, hc, he⟩ := (Multiset.map_eq_cons c s t p).mpr h
  exact ⟨i, s.erase i, hc, (Multiset.cons_erase hi).symm, he⟩

/-- Section 3 in terms of the original induction data. The forgetful images supply
the unit, nonvanishing, Gram and dimension equations. Twists are roots of unity,
are trivial on constituents of `I(1)`, and have trace zero on `I(X)`. -/
theorem coefficient_le_one_of_central_induction {I : Type*} (s : Multiset I)
    (c : I → ℕ × ℕ) (θ : I → ℂ) (n : ℕ) (d : ℂ)
    (hd : d ^ 2 = 1 + (n : ℂ) * d)
    (hunit : (1, 0) ∈ s.map c) (hnz : (0, 0) ∉ s.map c)
    (h₁₁ : (s.map fun i => (c i).1 ^ 2).sum = 2)
    (h₁₂ : (s.map fun i => (c i).1 * (c i).2).sum = n)
    (h₂₂ : (s.map fun i => (c i).2 ^ 2).sum = n ^ 2 + 2)
    (htorsion : ∀ i ∈ s, IsOfFinOrder (θ i))
    (htriv : ∀ i ∈ s, (c i).1 ≠ 0 → θ i = 1)
    (htrace : (s.map fun i => ((c i).2 : ℂ) * θ i * ((c i).1 + (c i).2 * d)).sum = 0) :
    n ≤ 1 := by
  classical
  have hM := induction_columns n (s.map c) hunit hnz
    (by simpa only [Multiset.map_map, Function.comp_def] using h₁₁)
    (by simpa only [Multiset.map_map, Function.comp_def] using h₁₂)
    (by simpa only [Multiset.map_map, Function.comp_def] using h₂₂)
  obtain ⟨u, s₁, hu, rfl, hm₁⟩ := split_column c hM
  obtain ⟨a, s₂, ha, rfl, hm₂⟩ := split_column c hm₁
  obtain ⟨b, s₃, hb, rfl, hm₃⟩ := split_column c hm₂
  obtain ⟨b', s₄, hb', rfl, hm₄⟩ := split_column c hm₃
  have hs₄ : s₄ = 0 := Multiset.map_eq_zero.mp hm₄
  subst s₄
  have htwist := htriv a (by simp) (by simp [ha])
  obtain ⟨k, hk, hθ⟩ := isOfFinOrder_iff_pow_eq_one.mp (htorsion b (by simp))
  obtain ⟨l, hl, hθ'⟩ := isOfFinOrder_iff_pow_eq_one.mp (htorsion b' (by simp))
  apply coefficient_le_one_of_twist_trace n d (θ b) (θ b') k l hk.ne' hl.ne' hθ hθ' hd
  simp [hu, ha, hb, hb', htwist] at htrace
  rw [hd]
  linear_combination htrace


open CatLib CategoryTheory

namespace Presentation

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (P : Presentation ℂ C)

private theorem character_value (χ : GrothendieckRing C →+* ℂ) (V : C) :
    χ (GrothendieckRing.of V) = (Module.finrank ℂ ((fusionUnitClass ℂ).rep ⟶ V) : ℂ) +
      (Module.finrank ℂ (P.x.rep ⟶ V) : ℂ) * χ (GrothendieckRing.of P.x.rep) := by
  let q := P.ringEquiv.symm (GrothendieckRing.of V)
  let ψ := χ.comp P.ringEquiv.toRingHom
  have h := congrArg ψ (QuadraticAlgebra.re_smul_add_im_smul q)
  rw [map_add, map_zsmul, map_zsmul, map_one] at h
  change _ + q.im • χ (P.ringEquiv QuadraticAlgebra.omega) = χ (P.ringEquiv q) at h
  rw [P.generator] at h
  change _ = χ (P.ringEquiv (P.ringEquiv.symm _)) at h
  rw [RingEquiv.apply_symm_apply] at h
  simpa [q, P.coordinates, zsmul_eq_mul] using h.symm

/-- Given the central induction and twist theorems, every actual rank-two categorical
presentation has coefficient zero or one. The numerical dimension equation, Gram
entries, twists of constituents and scalar moment are consequences of categorical data. -/
theorem coefficient_le_one_of_induction {D : Type*} [Category* D] [BraidedFusionCategory ℂ D] [Fintype (SimpleClass D)]
    (F : D ⥤ C) [F.Additive] [F.Linear ℂ] [F.Monoidal] [F.Faithful] {I : C ⥤ D}
    (adj : F ⊣ I) (hI : ∀ j : SimpleClass C, Nonempty (F.obj (I.obj j.rep) ≅ P.kernelObj j.rep))
    (r : RibbonStructure D) (χ : GrothendieckRing C →+* ℂ)
    (hpres : ∀ b : SimpleClass D, ribbonTrace ℂ r b.rep (𝟙 b.rep) = χ (GrothendieckRing.of (F.obj b.rep)))
    (horder : ∀ b : SimpleClass D, IsOfFinOrder (End.of (r.θ.hom.app b.rep)))
    (hunit : r.θ.hom.app (I.obj (fusionUnitClass ℂ).rep) = 𝟙 _)
    (hzero : r.trace (r.θ.hom.app (I.obj P.x.rep)) = 0) : P.n ≤ 1 := by
  classical
  let d := χ (GrothendieckRing.of P.x.rep)
  have hsq := congrArg (fun a => χ (P.ringEquiv a))
    (@QuadraticAlgebra.omega_pow_two_eq_add ℤ 1 (P.n : ℤ) _)
  have hd : d ^ 2 = 1 + (P.n : ℂ) * d := by
    simpa [d, P.generator, map_zsmul, zsmul_eq_mul] using hsq
  obtain ⟨h₁, h₂, h₃⟩ := P.gram F adj hI
  apply coefficient_le_one_of_central_induction Finset.univ.val (P.column F) (twistScalar ℂ r) P.n d hd
  · exact Multiset.mem_map.mpr ⟨fusionUnitClass ℂ, Finset.mem_univ _, P.unit_column F⟩
  · rintro h
    obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h
    exact P.column_ne_zero F b hb
  · simpa only [Finset.sum_map_val] using h₁
  · simpa only [Finset.sum_map_val] using h₂
  · simpa only [Finset.sum_map_val] using h₃
  · exact fun b _ => twistScalar_isOfFinOrder ℂ r b (horder b)
  · intro b _ hb
    apply twistScalar_eq_one_of_occurs ℂ r _ hunit
    rwa [adjoint_multiplicity ℂ adj]
  · have moment := twist_moment_of_trace_zero ℂ r _ hzero
    have val (b : SimpleClass D) := (hpres b).trans (P.character_value χ (F.obj b.rep))
    simp_rw [adjoint_multiplicity ℂ adj, val] at moment
    simpa only [Finset.sum_map_val, column, restrictionCoeff, d] using moment

end Presentation
end CatLib.RankTwo
