/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction

/-! # Separation of the based rings by a quadratic expression in fusion coefficients

The sum of `Nᵢⱼᵏ Nⱼᵢᵏ` over all triples is the trace of the Gram matrix
of central restriction, computed on the side of the underlying category.
Computing it on the center side gives the sum of `mᵦ / S₀ᵦ`.
For these data the nine possible vacuum vectors give nine distinct values,
so one does not need the dimension profiles to distinguish the based rings.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace CatLib.FusionCenter.Restriction

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
attribute [local instance] centerRigid fusionCategory_center

/-- The trace of the ordinary multiplication-coefficient pairing. -/
def pairingTrace : ℕ :=
  ∑ i : SimpleClass C, ∑ j : SimpleClass C, ∑ k : SimpleClass C,
    fusionMultiplicity ℂ i.rep j.rep k.rep * fusionMultiplicity ℂ j.rep i.rep k.rep

variable {C}
theorem pairingTrace_invariant {D : Type*} [Category* D] [FusionCategory ℂ D]
    [Fintype (SimpleClass D)] (e : SimpleClass C ≃ SimpleClass D)
    (f : ∀ i j k, fusionMultiplicity ℂ i.rep j.rep k.rep =
      fusionMultiplicity ℂ (e i).rep (e j).rep (e k).rep) :
    pairingTrace C = pairingTrace D := by
  exact Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j =>
    Fintype.sum_equiv e _ _ fun k => congrArg₂ (· * ·) (f i j k) (f j i k)

local notation "L" => SimpleClass (Center C)
variable [Fintype (SimpleClass (Center C))]

theorem pairingTrace_gram :
    pairingTrace C = ∑ b : L, ∑ i : SimpleClass C, coeff b i * coeff b i := by
  rw [Finset.sum_comm (f := fun b i => coeff b i * coeff b i)]
  apply Finset.sum_congr rfl
  intro i _
  refine Eq.trans ?_ (induction_gram_tensor i i).symm
  apply Finset.sum_congr rfl
  intro j _
  refine Eq.trans ?_ (hom_finrank_map_eq_sum_simples ℂ (𝟭 C)
    (i.rep ⊗ j.rep) (j.rep ⊗ i.rep)).symm
  apply Finset.sum_congr rfl
  intro k _
  change _ = _ * Module.finrank ℂ ((i.rep ⊗ j.rep) ⟶ k.rep)
  rw [← simple_hom_finrank_swap ℂ k.rep]
  exact Nat.mul_comm ..

/-- The trace is the sum of reciprocal normalized vacuum entries weighted
by the multiplicities in the induced unit. -/
theorem pairingTrace_eq (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) :
    (pairingTrace C : ℂ) =
      ∑ l : L, 1 / centerNormalizedS p r (fusionUnitClass ℂ) l * vacuum l := by
  let S := centerNormalizedS p r
  have norm (l : L) : ∑ b, conj (S b l) * S b l = 1 := by
    have q := congrArg (fun H : Matrix L L ℂ => H l l) (centerNormalizedS_unitary p hs r ht)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def] using q
  rw [pairingTrace_gram]
  simp only [Nat.cast_sum, Nat.cast_mul, spectrum p hs r ht]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_mul, ← Finset.sum_div, norm]

end CatLib.FusionCenter.Restriction

namespace CatLib.MoritaClassification.HeckeCenter
open FusionCenter FusionCenter.Restriction
attribute [local instance] centerRigid fusionCategory_center

/-- Trace values in the order of `fixedList`. -/
def traceValue : Fin 9 → ℕ :=
  ![1093,1114,1135,1133,1154,1175,1194,1215,1255]

theorem traceValue_injective : Function.Injective traceValue :=
  show ∀ ⦃i j⦄, traceValue i = traceValue j → i = j by decide

private def reciprocal (j : Fin 7) : ℝ :=
  ![300+480*φ,780-480*φ,4,5,20,15+15*φ,30-15*φ] j

private theorem reciprocal_eq (j : Fin 7) : reciprocal j = 60 / scaledS 0 j := by
  have eq : reciprocal j * scaledS 0 j = 60 := by
    fin_cases j <;> norm_num [reciprocal, scaledS, scaledSKey] <;>
      first | linear_combination (-3840) * Real.goldenRatio_sq
            | linear_combination (-60) * Real.goldenRatio_sq
  exact (eq_div_iff (fun z => by rw [z,mul_zero] at eq; norm_num at eq)).mpr eq

private theorem traceValue_eq (n : Fin 9) :
    ∑ j, reciprocal j * (fixedList n (twistOne j) : ℝ) = traceValue n := by
  fin_cases n <;>
    norm_num [Fin.sum_univ_succ, reciprocal, fixedList, parameters, twistOne,
      candidate, twistExponent, traceValue] <;> ring

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]
    (h : HeckeCenter C)

/-- Evaluation of the trace on the actual restriction matrix. -/
theorem pairingTrace_value (n : Fin 9) (hn : h.m = fixedList n)
    [Fintype (SimpleClass C)] : pairingTrace C = traceValue n := by
  let e := h.e
  let := Fintype.ofEquiv (Fin 29) e
  apply Nat.cast_injective (R := ℂ)
  have q := pairingTrace_eq h.p h.spherical (ribbonCenterOfSpherical ℂ h.p h.spherical)
    (centerBraidingTwist_induced h.p)
  let f := fun j : Fin 29 => 1 / sphericalS h.p h.spherical (h.e 0) (h.e j) * h.m j
  have eq : (pairingTrace C : ℂ) = ∑ j, f j := by
    rw [q, ← h.e.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    unfold f sphericalS
    rw [h.unit]
    congr 2
    congr 1
    all_goals exact Subsingleton.elim _ _
  rw [eq]
  have support : ∑ j, f j = ∑ k, f (twistOne k) := by
    have inj : Function.Injective twistOne := by
      change ∀ ⦃i j : Fin 7⦄, twistOne i = twistOne j → i = j
      decide
    symm
    refine (Finset.sum_image (f := f) inj.injOn).symm.trans ?_
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have cover : ∀ b, twistExponent b = 0 → ∃ k, twistOne k = b := by decide
    have ne : twistExponent j ≠ 0 := by
      intro z
      obtain ⟨k,rfl⟩ := cover j z
      exact hj (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    simp [f,h.fixed.support j ne]
  rw [support, ← Complex.ofReal_natCast, ← traceValue_eq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [f, hn, h.entry, reciprocal_eq, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, div_div_eq_mul_div, one_mul]

/-- An arbitrary isomorphism of the based multiplication tables forces
the same vacuum vector. No categorification of the based isomorphism or
input list of simple dimensions is required. -/
theorem eq_of_based_iso (k : HeckeCenter D) (e : SimpleClass C ≃ SimpleClass D)
    (f : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep) : h.m = k.m := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  obtain ⟨i,hi⟩ := isFixed_iff.mp h.fixed
  obtain ⟨j,hj⟩ := isFixed_iff.mp k.fixed
  have q := pairingTrace_invariant e f
  rw [h.pairingTrace_value i hi, k.pairingTrace_value j hj] at q
  rw [hi, hj, traceValue_injective q]

end CatLib.MoritaClassification.HeckeCenter
