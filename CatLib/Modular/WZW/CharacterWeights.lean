/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:44:08 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterOrbit

/-! # Weyl symmetry and triangular support of integral weight sums -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open QuantumGroup QuantumGroup.Lusztig WeightModule WeightModule.Weyl
open CategoryTheory Module LieTheory.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}
local notation "D" => t.quantumDatum k
local notation "I" => Fin t.rank
local notation "L" => t.levelForm.lattice

namespace DynkinType

private theorem expansion {V : Type} [AddCommGroup V] [Module ℂ V]
    {J A : Type} [Fintype J] [AddCommMonoid A] [Module ℂ A]
    (p : Basis J ℂ V) (e : V ≃ₗ[ℂ] V) (f : J → A) :
    ∑ i, f i = ∑ i, ∑ j, (p.repr (e (p i)) j * p.repr (e.symm (p j)) i) • f i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := congrArg (fun x => p.repr x i) (e.symm_apply_apply (p i))
  conv_lhs at he => rw [← p.sum_repr (e (p i))]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Basis.repr_self, Finsupp.single_eq_same] at he
  rw [← Finset.sum_smul, he, one_smul]

variable (t k) (X : t.WeightModules k) (hX : X.HasIntegralWeights)
local notation "μ" => fun (i : X.Index) => t.dynkinCoordinates.symm (X.p.degree i)
include hX

theorem onLattice_word_exists (w : t.WeylGroup) :
    ∃ e : X.obj.V ≃ₗ[ℂ] X.obj.V, ∀ i,
      X.p.proj (t.dynkinCoordinates (t.onLattice w ((μ) i))) (e (X.p.basis i)) =
        e (X.p.basis i) := by
  let := Fintype.ofFinite (t.realisation ℝ).idx
  obtain ⟨w,rfl⟩ := t.weylEquiv.surjective w
  obtain ⟨l,rfl⟩ := LieTheory.WeylWord.exists_word (t.base ℝ) w
  rw [← t.wordEval_unmap]
  refine ⟨word X hX (l.map (t.simpleIndex ℝ).symm), fun i => ?_⟩
  rw [t.onLattice_word k, Equiv.apply_symm_apply, word_proj, WeightBasis.proj_basis,
    ite_eq_left rfl]

variable [Fintype X.Index]

/-- Sum of a function of the weights is unchanged by a finite Weyl group element. -/
theorem sum_onLattice {A : Type} [AddCommMonoid A] [Module ℂ A]
    (w : t.WeylGroup) (f : L → A) :
    ∑ i, f (t.onLattice w ((μ) i)) = ∑ i, f ((μ) i) := by
  obtain ⟨e,he⟩ := t.onLattice_word_exists k X hX w
  rw [expansion X.p.basis e, expansion X.p.basis e.symm (fun i => f ((μ) i)),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [LinearEquiv.symm_symm, mul_comm]
  by_cases h : X.p.basis.repr (e (X.p.basis i)) j = 0
  · rw [h, mul_zero, zero_smul, zero_smul]
  have c := X.p.proj_repr (t.dynkinCoordinates (t.onLattice w ((μ) i))) (e (X.p.basis i)) j
  rw [he] at c
  have hc : X.p.degree j = t.dynkinCoordinates (t.onLattice w ((μ) i)) := by
    by_contra hn
    rw [ite_eq_right hn] at c
    exact h c
  simp only [hc, Equiv.symm_apply_apply]

theorem character_alternant (y : L) :
    ∑ i, t.translatedSum ((μ) i) y = ∑ i, t.translatedSum 0 (((μ) i) + y) := by
  unfold translatedSum
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := X.Index))]
  refine Finset.sum_congr rfl fun w _ => ?_
  erw [← t.sum_onLattice k X hX w (fun u =>
    Finsupp.single (u + t.onLattice w y) (sign (t.rootPairing ℝ) w))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zero_add]
  exact congrArg (fun z : L => Finsupp.single z (sign (t.rootPairing ℝ) w))
    (Subtype.ext (map_add w.val _ _).symm)

end DynkinType

namespace Weight
variable (a : Weight t k) {X : t.WeightModules k} {x : X.obj.V}

theorem proj_above_level (h : GradedHighest a.val X x) {f : t.restricted k}
    (hf : f ∈ rootPart (D) .neg) (b : I → ℤ)
    (hb : t.signedLevel a.degree < t.signedLevel b) :
    X.p.proj b (X.obj.ρ f x) = 0 := by
  revert b
  refine rootPart_induction (D) .neg (P := fun g => ∀ b, t.signedLevel a.degree < t.signedLevel b →
    X.p.proj b (X.obj.ρ g x) = 0) hf ?_ ?_ ?_ ?_
  · intro b hb
    rw [map_one, Module.End.one_apply]
    have e := X.p.projectors.apply_of_mem (b := a.degree) ⟨x,h.proj⟩ b
    rw [ite_eq_right (fun h => hb.ne (congrArg t.signedLevel h))] at e
    exact e
  · intro r g ih b hb
    rw [map_smul, LinearMap.smul_apply, map_smul, ih b hb, smul_zero]
  · intro f g ih ig b hb
    rw [map_add, LinearMap.add_apply, map_add, ih b hb, ig b hb, add_zero]
  · intro i n f ih b hb
    rw [map_mul, Module.End.mul_apply, WeightModule.proj_dp, ih, map_zero]
    have e : displacement (D) .neg i n = -(n • t.cartan i) := by
      ext j
      simp [DynkinType.displacement_neg]
    rw [e, sub_neg_eq_add, map_add, map_nsmul]
    exact hb.trans_le (le_add_of_nonneg_right (nsmul_nonneg (t.signedLevel_simple i) n))

theorem level_bound [Simple X] (h : GradedHighest a.val X x)
    {b : I → ℤ} {y : X.obj.V} (hy : X.p.proj b y = y) (hn : y ≠ 0) :
    t.signedLevel b ≤ t.signedLevel a.degree := by
  obtain ⟨r,hr⟩ := X.cyclic h.proj h.ne_zero y
  obtain ⟨f,hf,e⟩ := a.negative_action h.toBoundedHighest r
  by_contra! hb
  have c := a.proj_above_level h hf b hb
  rw [e,hr,hy] at c
  exact hn c

end Weight
end CatLib.WZW
