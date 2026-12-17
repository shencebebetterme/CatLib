/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:15:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimeSquare
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionRing.Grading.PrimePower

/-! # Nonintegral simples in two-prime dimension

A nonintegral simple forces a nontrivial square-class grading and hence
a faithful grading of order two. In dimension `p * q` with `p < q` prime,
the neutral component is pointed of dimension `q`. The other component
contains precisely the specified simple.

See Etingof, Gelaki and Ostrik, *Classification of fusion categories of
dimension pq*, Theorem 3.1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local notation "Z₂" => Multiplicative (ZMod 2)

/-- The nontrivial square-class grading of a weakly integral fusion category
with a nonintegral simple has a faithful quotient grading by `ℤ/2`. -/
theorem IsWeaklyIntegralFusion.exists_binary_grading {k C : Type*} [Field k]
    [IsAlgClosed k] [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (h : IsWeaklyIntegralFusion (C := C) k) (i : SimpleClass C)
    (ni : ∀ n : ℤ, fusionFPDim k i.rep ≠ n) :
    ∃ d : FusionGrading k C Z₂, d.IsFaithful := by
  let B := fusionBasedRingData (C := C) k
  obtain ⟨N,dim⟩ := h
  obtain ⟨D⟩ := B.exists_dimension_grading (fusionBasedRingData_isFusion k).2
    ⟨N,(fusionGlobalFPDim_eq_basedRing k).symm.trans dim⟩
  have ne : D.grading.degree i ≠ 1 := by
    intro eq
    obtain ⟨m,_,hm⟩ := D.multiple i
    apply ni m
    rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
    simpa [eq,D.neutral] using! hm
  let := D.finite
  let : Nontrivial D.group := ⟨_,_,ne⟩
  have pg : IsPGroup 2 D.group := fun g => ⟨1,by simpa using D.square g⟩
  obtain ⟨f,surj⟩ := exists_cyclic_quotient_of_isPGroup Nat.prime_two pg
  exact ⟨⟨f ∘ D.grading.degree, fun a b c e =>
    (congrArg f (D.grading.mul_degree a b c e)).trans (map_mul ..)⟩,surj.comp D.faithful⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- In dimension `p * q`, a nonintegral simple `i` forces `p = 2`.
There is a faithful binary grading whose neutral part has dimension `q`
and consists of sums of invertibles. Its other component has just the
class `i`, with `FPdim(i)² = q`. -/
theorem FusionGrading.nonintegral_two_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (dim : fusionGlobalFPDim (C := C) ℂ = ((p * q : ℕ) : ℝ))
    (i : SimpleClass C) (ni : ∀ n : ℤ, fusionFPDim ℂ i.rep ≠ n) :
    p = 2 ∧ fusionFPDim ℂ i.rep ^ 2 = (q : ℝ) ∧
      ∃ d : FusionGrading ℂ C Z₂, d.IsFaithful ∧ d.neutralClasses.fpDim = (q : ℝ) ∧
        (∀ j, d.degree j = 1 → IsTensorInvertible j.rep) ∧
        ∀ j, d.degree j ≠ 1 ↔ j = i := by
  have two : p = 2 := by
    rcases hp.eq_two_or_odd' with e|odd
    · exact e
    have oq := hq.eq_two_or_odd'.resolve_left (by have := hp.two_le; omega)
    have integral := isIntegralFusion_of_odd_globalFPDim ℂ (C := C) (n := (p*q : ℕ))
      (by exact_mod_cast odd.mul oq) (by exact_mod_cast dim)
    obtain ⟨n,e⟩ := integral i.rep
    exact (ni n e).elim
  subst p
  have weak : IsWeaklyIntegralFusion (C := C) ℂ := ⟨(2*q : ℕ),by exact_mod_cast dim⟩
  obtain ⟨d,faithful⟩ := weak.exists_binary_grading i ni
  let S := d.neutralClasses
  let := S.fusionCategory
  let := SimpleClass.fintype ℂ S.Category
  have total := d.faithful_iff_fpDim.mp faithful
  rw [dim, Nat.cast_mul] at total
  simp only [Fintype.card_multiplicative,ZMod.card] at total
  have eq : S.fpDim = (q : ℝ) := (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) total).symm
  have pointed := pointed_of_prime_globalFPDim (C := S.Category) hq eq
  have inv (j : SimpleClass C) (hj : d.degree j = 1) : IsTensorInvertible j.rep := by
    let x := S.simpleEquiv.symm ⟨j,hj⟩
    have hx := fusionFPDim_rep_of_invertible ℂ x (pointed _ inferInstance)
    rw [S.fpDim_obj] at hx
    have e := S.underlyingRepIso x
    rw [show S.simpleEquiv x = ⟨j,hj⟩ from S.simpleEquiv.apply_symm_apply _] at e
    apply tensorInvertible_of_fusionFPDim_sq ℂ
    rw [fusionFPDim_iso ℂ e,hx,one_pow]
  have odd : d.degree i ≠ 1 := fun e => ni 1 (by simpa using fusionFPDim_rep_of_invertible ℂ i (inv i e))
  let B := fusionBasedRingData (C := C) ℂ
  have component := (B.componentFPDim_eq_neutral d (fusionBasedRingData_isFusion ℂ).2 faithful
    (d.degree i)).trans (d.fpDim_neutralClasses.symm.trans eq)
  rw [d.componentFPDim_eq_card_mul_sq inv i] at component
  obtain ⟨m,_,dm⟩ := weak.simple_fpDim_sqrt ℂ i.rep
  rw [dm,Real.sq_sqrt (Nat.cast_nonneg _)] at component ⊢
  norm_cast at component
  rcases (Nat.dvd_prime hq).mp (Dvd.intro_left _ component : m ∣ q) with one|rfl
  · exact (ni 1 (by simp [dm,one])).elim
  refine ⟨rfl,rfl,d,faithful,eq,inv,fun j => ⟨fun hj => ?_,fun h => h.symm ▸ odd⟩⟩
  have card := Nat.mul_right_cancel hq.pos (component.trans (one_mul _).symm)
  have same : d.degree j = d.degree i :=
    (show ∀ a b : Z₂, a ≠ 1 → b ≠ 1 → a = b by decide) _ _ hj odd
  obtain ⟨a,e⟩ := Finset.card_eq_one.mp card
  have singleton (l : SimpleClass C) (hl : d.degree l = d.degree i) : l = a := by
    have mem := congrArg (fun s : Finset (SimpleClass C) => l ∈ s) e
    simpa [hl] using mem.symm
  exact (singleton j same).trans (singleton i rfl).symm

end CatLib
