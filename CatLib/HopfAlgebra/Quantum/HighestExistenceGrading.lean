/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:21:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.IntegralIntertwiner

/-! # Integral grading of a cyclic representation

At a root of unity the torus alone need not distinguish integral weights.
We first propagate all shifted binomial eigenvalues to a spanning set.
Comparison on a basis extracted from this set forces the divided powers
to act homogeneously.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι}

/-- The full Cartan eigenvalue conditions before choosing a grading. -/
structure HasToralCharacter (X : FiniteModuleRep k (Specialized D)) (a : ι → ℤ)
    (x : X.V) : Prop where
  weight : HasWeight D X a x
  binomial : ∀ (i : ι) (c : ℤ) (n t : ℕ), a i + c = n →
    X.ρ (toralBinomial D i c t) x = quantumChoose (D.param i) n t • x

namespace HasToralCharacter
variable {X : FiniteModuleRep k (Specialized D)} {a : ι → ℤ} {x : X.V}
    (hx : HasToralCharacter X a x)

include hx

/-- The toral character is integral for any grading placing the vector at this weight. -/
theorem integralWeight {J : Type} {p : WeightBasis D X J} (hp : p.proj a x = x) :
    (⟨X,J,p⟩ : WeightModule D).IntegralWeight a x := by
  refine ⟨hp,fun i t => ?_⟩
  simpa only [quantumChoose_eq_zero _ (Nat.succ_pos _), zero_smul] using
    hx.binomial i (-a i) 0 (t+1) (by simp)

theorem shift (s : Half) (j : ι) (n : ℕ) :
    HasToralCharacter X (a + displacement D s j n) (X.ρ (dp D s j n) x) := by
  refine ⟨hasWeight_dp D hx.weight s j n, ?_⟩
  intro i c m t h
  rw [← End.mul_apply, ← map_mul, toralBinomial_mul_dp, map_mul, End.mul_apply,
    hx.binomial i _ m t (by simp only [Pi.add_apply] at h; omega), map_smul]

private theorem span_eq_top (hc : ∀ y : X.V, ∃ r, X.ρ r x = y) :
    Submodule.span k {v : X.V | ∃ μ, HasToralCharacter X μ v} = ⊤ := by
  let P := Submodule.span k {v : X.V | ∃ μ, HasToralCharacter X μ v}
  have stable (r : Specialized D) (e : ∀ μ v, HasToralCharacter X μ v → X.ρ r v ∈ P) :
      P ≤ P.comap (X.ρ r) := by
    apply Submodule.span_le.mpr
    rintro v ⟨μ,h⟩
    exact e μ v h
  apply top_unique
  intro y hy
  clear hy
  obtain ⟨r,rfl⟩ := hc y
  change X.ρ r x ∈ P
  induction r using generator_induction D with
  | one =>
    rw [map_one, End.one_apply]
    exact Submodule.subset_span ⟨_,hx⟩
  | smul c r hr =>
    rw [map_smul, LinearMap.smul_apply]
    exact P.smul_mem _ hr
  | add r s hr hs =>
    rw [map_add, LinearMap.add_apply]
    exact P.add_mem hr hs
  | gen s i n r hr =>
    rw [map_mul, End.mul_apply]
    exact stable (dp D s i n) (fun _ _ h => Submodule.subset_span ⟨_,h.shift s i n⟩) hr
  | tor i r hr =>
    rw [map_mul, End.mul_apply]
    refine stable (specialize D (torus D i)) ?_ hr
    intro μ v hv
    rw [hv.weight i]
    exact P.smul_mem _ (Submodule.subset_span ⟨_,hv⟩)
  | inv i r hr =>
    rw [map_mul, End.mul_apply]
    refine stable (specialize D (torusInv D i)) ?_ hr
    intro μ v hv
    rw [hv.weight.torusInv_apply i]
    exact P.smul_mem _ (Submodule.subset_span ⟨_,hv⟩)

private theorem support {J : Type} (B : Basis J k X.V) (d : J → ι → ℤ)
    (hd : ∀ j, HasToralCharacter X (d j) (B j)) (j : J) (hne : B.repr x j ≠ 0) :
    d j = a := by
  let := B.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
  funext i
  obtain ⟨lo,hlo⟩ := (Set.finite_range fun l => d l i).bddBelow
  let c := -min lo (a i)
  have ha : 0 ≤ a i + c := by dsimp [c]; omega
  have hdeg (l : J) : 0 ≤ d l i + c := by
    have h : lo ≤ d l i := hlo ⟨l,rfl⟩
    dsimp [c]
    omega
  have eq : quantumChoose (D.param i) (d j i + c).toNat =
      quantumChoose (D.param i) (a i + c).toNat := by
    funext t
    have hdiag : B.coord j ∘ₗ X.ρ (toralBinomial D i c t) =
        quantumChoose (D.param i) (d j i + c).toNat t • B.coord j := by
      apply B.ext
      intro l
      rw [LinearMap.comp_apply, (hd l).binomial i c _ t (Int.toNat_of_nonneg (hdeg l)).symm,
        map_smul, LinearMap.smul_apply, Basis.coord_apply, B.repr_self, Finsupp.single_apply]
      split
      · subst l; rfl
      · rw [smul_zero, smul_zero]
    apply mul_right_cancel₀ hne
    have e := LinearMap.congr_fun hdiag x
    rw [LinearMap.comp_apply, hx.binomial i c _ t (Int.toNat_of_nonneg ha).symm,
      map_smul, LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul, smul_eq_mul] at e
    exact e.symm
  have := choose_injective _ eq
  have := hdeg j
  omega

/-- Generate a weight basis from a cyclic vector with all toral eigenvalues. -/
theorem exists_weightBasis (hc : ∀ y : X.V, ∃ r, X.ρ r x = y) :
    ∃ (J : Type) (p : WeightBasis D X J), p.proj a x = x := by
  obtain ⟨b,hb,hspan,hli⟩ :=
    exists_linearIndependent k {v : X.V | ∃ μ, HasToralCharacter X μ v}
  let B : Basis b k X.V := Basis.mk hli (by rw [Subtype.range_val, hspan, hx.span_eq_top hc])
  have hB (j : b) : ∃ μ, HasToralCharacter X μ (B j) := by
    rw [show B j = j.val from Basis.mk_apply ..]
    exact hb j.property
  choose d hd using hB
  let p : WeightBasis D X b := {
    basis := B
    degree := d
    toral := fun j => (hd j).weight
    shift := fun s i n j l hn => ((hd j).shift s i n).support B d hd l hn }
  refine ⟨b,p,?_⟩
  apply p.basis.ext_elem
  intro j
  rw [WeightBasis.proj_repr]
  split
  · rfl
  · symm
    by_contra hn
    exact ‹p.degree j ≠ a› (hx.support B d hd j hn)

end HasToralCharacter
end CatLib.QuantumGroup.Lusztig
