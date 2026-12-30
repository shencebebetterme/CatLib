/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:03:41 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeValue
public import CatLib.Modular.WZW.BoundedAbove
public import CatLib.CategoryTheory.Linear.LiftRetracts

/-! # Character evaluation at rotations of the shifted vacuum

All integral weights of an indecomposable type-one module have the same class
modulo the root lattice. Translating any Weyl image of the shifted vacuum
by the period times a coweight consequently multiplies the pivotal
dimension by the central character of the top degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (t : DynkinType) (k : ℕ)
local notation "I" => Fin t.rank
local notation "D" => t.quantumDatum k

private theorem invariant_displacement (f : (I → ℤ) → ℂ)
    (hf : ∀ b i, f (b + t.cartan i) = f b) (b : I → ℤ) (s : Half) (i : I) (n : ℕ) :
    f (b + displacement (D) s i n) = f b := by
  induction n with
  | zero => rw [show displacement (D) s i 0 = 0 by ext; simp [displacement], add_zero]
  | succ n ih =>
    cases s with
    | pos =>
      rw [show displacement (D) .pos i (n+1) = displacement (D) .pos i n + t.cartan i by
        ext j; simp [displacement_pos, add_mul], ← add_assoc, hf, ih]
    | neg =>
      rw [← hf _ i, add_assoc, show displacement (D) .neg i (n+1) + t.cartan i =
        displacement (D) .neg i n by ext j; simp [displacement_neg, add_mul], ih]

private theorem invariant_endomorphism (X : t.TypeOneModules k) (f : (I → ℤ) → ℂ)
    (hf : ∀ b i, f (b + t.cartan i) = f b) :
    ∃ u : X ⟶ X, ∀ i, u.hom.val.hom.hom (X.obj.p.basis i) =
      f (X.obj.p.degree i) • X.obj.p.basis i := by
  let Y := X.obj
  let T : Module.End ℂ Y.obj.V :=
    Y.p.basis.constr ℂ fun i => f (Y.p.degree i) • Y.p.basis i
  have diag (i) : T (Y.p.basis i) = f (Y.p.degree i) • Y.p.basis i := Basis.constr_basis _ _ _ _
  have aux (r : t.restricted k) (h : ∀ i, ∃ c : ℂ, Y.obj.ρ r (Y.p.basis i) = c • Y.p.basis i) :
      Commute T (Y.obj.ρ r) := by
    apply Y.p.basis.ext
    intro i
    obtain ⟨c,hc⟩ := h i
    rw [Module.End.mul_apply, Module.End.mul_apply, hc, diag, map_smul, map_smul, hc, diag,
      smul_comm]
  have gen (s : Half) (i : I) (n : ℕ) : Commute T (Y.obj.ρ (dp (D) s i n)) := by
    apply Y.p.basis.ext
    intro l
    let y := Y.obj.ρ (dp (D) s i n) (Y.p.basis l)
    rw [Module.End.mul_apply, Module.End.mul_apply, diag, map_smul]
    let := Y.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.V)
    change T y = f (Y.p.degree l) • y
    rw [← Y.p.basis.sum_repr y, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : Y.p.basis.repr y m = 0
    · rw [h, zero_smul, map_zero, smul_zero]
    rw [map_smul, diag, Y.p.shift s i n l m h, t.invariant_displacement k f hf, smul_comm]
  have comm (r : t.restricted k) : Commute T (Y.obj.ρ r) := by
    induction r using generator_induction (D) with
    | one => rw [map_one]; exact Commute.one_right _
    | smul c r hr => rw [map_smul]; exact hr.smul_right c
    | add r u hr hu => rw [map_add]; exact hr.add_right hu
    | gen s i n r hr => rw [map_mul]; exact (gen s i n).mul_right hr
    | tor i r hr => rw [map_mul]; exact (aux _ fun l => ⟨_,Y.p.toral l i⟩).mul_right hr
    | inv i r hr =>
      rw [map_mul]
      exact (aux _ fun l => ⟨_,(Y.p.toral l).torusInv_apply i⟩).mul_right hr
  let v : Y.obj ⟶ Y.obj := ⟨ModuleCat.ofHom T,fun r x => LinearMap.congr_fun (comm r).eq x⟩
  refine ⟨⟨⟨v,?_⟩⟩,diag⟩
  intro a
  apply ModuleCat.hom_ext
  apply Y.p.basis.ext
  intro i
  change Y.p.proj a (T (Y.p.basis i)) = T (Y.p.proj a (Y.p.basis i))
  rw [diag,map_smul,WeightBasis.proj_basis]
  split
  · exact (diag i).symm
  · rw [smul_zero,map_zero]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The projector onto a fixed value of a root-invariant function splits.
Indecomposability forces all basis weights to have that same value. -/
theorem degree_invariant_of_indecomposable {α : Type*} (X : t.TypeOneModules k) (d : Indecomposable X)
    (f : (I → ℤ) → α) (hf : ∀ b i, f (b + t.cartan i) = f b) (i j : X.obj.Index) :
    f (X.obj.p.degree j) = f (X.obj.p.degree i) := by
  let g := fun a => if f a = f (X.obj.p.degree i) then (1 : ℂ) else 0
  obtain ⟨u, hu⟩ := t.invariant_endomorphism k X g (by intro b l; simp [g,hf])
  have hp : u ≫ u = u := by
    apply (typeOne (D)).ι.map_injective
    apply WeightModule.hom_ext
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    apply X.obj.p.basis.ext
    intro l
    change u.hom.val.hom.hom (u.hom.val.hom.hom (X.obj.p.basis l)) = _
    rw [hu,map_smul,hu]
    change _ = u.hom.val.hom.hom (X.obj.p.basis l)
    rw [hu]
    unfold g
    split <;> simp
  rcases idempotent_trivial d u hp with h | h
  · have e := hu i
    rw [h] at e
    change (0 : X.obj.obj.V) = _ at e
    exact (X.obj.p.basis.ne_zero i (by simpa [g] using e.symm)).elim
  · by_contra hn
    have e := hu j
    rw [h] at e
    change X.obj.p.basis j = _ at e
    exact X.obj.p.basis.ne_zero j (by simpa [g,hn] using e)

/-- A function on degrees invariant under simple-root translations is
constant on the support of any simple type-one module. -/
theorem degree_invariant {α : Type*} (X : t.TypeOneModules k) [Simple X] (f : (I → ℤ) → α)
    (hf : ∀ b i, f (b + t.cartan i) = f b) (a : I → ℤ) {x : X.obj.obj.V}
    (hx : X.obj.p.proj a x = x) (hn : x ≠ 0) (j : X.obj.Index) :
    f (X.obj.p.degree j) = f a := by
  obtain ⟨i,hi⟩ := degree_of_proj X hx hn
  rw [t.degree_invariant_of_indecomposable k X (indecomposable_of_simple _) f hf i j, hi]

/-- The central phase of an integral weight at a coweight. -/
def centralPhase (u : t.levelForm.lattice) (b : I → ℤ) : ℂ :=
  Complex.exp ((t.levelForm.form u (t.dynkinCoordinates.symm b) : ℂ) *
    (2 * (Real.pi : ℂ) * Complex.I))

theorem centralPhase_add_root (u : t.levelForm.lattice)
    (hu : ∀ i, (t.rootPairing ℝ).root' (t.simpleIndex ℝ i) u ∈ Set.range (Int.cast : ℤ → ℝ))
    (b : I → ℤ) (i : I) : t.centralPhase u (b+t.cartan i) = t.centralPhase u b := by
  obtain ⟨r,hr⟩ := hu i
  have he : t.levelForm.form u (t.dynkinCoordinates.symm (t.cartan i)) = (r : ℝ) := by
    have hn : (t.corootScale i : ℝ) ≠ 0 := by exact_mod_cast (t.corootScale_pos i).ne'
    rw [t.lattice_simple, map_smul, smul_eq_mul, t.levelForm.symmetric.eq, t.levelForm_simple,
      ← hr]
    exact inv_mul_cancel_left₀ hn _
  rw [centralPhase, centralPhase, t.lattice_add, Submodule.coe_add, map_add, he,
    Complex.ofReal_add, add_mul, Complex.exp_add, mul_eq_left₀ (Complex.exp_ne_zero _)]
  exact Complex.exp_eq_one_iff.mpr ⟨r,by simp⟩

/-- This character identity requires neither the Weyl character formula
nor any bound on the highest weight. -/
theorem probeValue_rotation (Z : t.TypeOneModules k) [Simple Z] (a j : I → ℕ) {x : Z.obj.obj.V}
    (hx : GradedHighest a Z.obj x) (w : t.WeylGroup) (u : t.levelForm.lattice)
    (hu : ∀ i, (t.rootPairing ℝ).root' (t.simpleIndex ℝ i) u ∈ Set.range (Int.cast : ℤ → ℝ))
    (hj : (t.shiftWeight j).val = w.val t.weylVector + (t.shiftedLevel k : ℝ) • u.val) :
    t.probeValue k Z j =
      t.centralPhase u (fun i => (a i : ℤ)) * t.probeValue k Z 0 := by
  let := Z.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Z.obj.obj.V)
  have hh : t.shiftWeight 0 = t.weylVector := by simp [shiftWeight, weylVector]
  rw [t.probeValue_eq, t.probeValue_eq, ← t.sum_onLattice k Z.obj Z.property w⁻¹
    (t.probePhase k 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← t.degree_invariant k Z _ (t.centralPhase_add_root u hu) _ hx.proj hx.ne_zero i]
  let μ := t.dynkinCoordinates.symm (Z.obj.p.degree i)
  have he : t.levelForm.form (w.val t.weylVector) μ =
      t.levelForm.form t.weylVector (t.onLattice w⁻¹ μ) := by
    rw [← t.levelForm.invariant w t.weylVector (t.onLattice w⁻¹ μ)]
    exact congrArg (t.levelForm.form (w.val t.weylVector)) (by
      change μ.val = (t.onLattice (w*w⁻¹) μ).val
      rw [mul_inv_cancel, onLattice_one])
  let z := 2 * (Real.pi : ℂ) * Complex.I
  change Complex.exp ((t.levelForm.form (t.shiftWeight j) μ / t.shiftedLevel k : ℝ) * z) =
    Complex.exp ((t.levelForm.form u μ : ℂ) * z) *
    Complex.exp ((t.levelForm.form (t.shiftWeight 0) (t.onLattice w⁻¹ μ) /
      t.shiftedLevel k : ℝ) * z)
  rw [hj, hh, LinearMap.map_add₂, LinearMap.map_smul₂, smul_eq_mul, he,
    add_div, mul_div_cancel_left₀ _ (show (t.shiftedLevel k : ℝ) ≠ 0 by
      exact_mod_cast (t.shiftedLevel_pos k).ne'), add_comm, Complex.ofReal_add, add_mul,
    Complex.exp_add]

end CatLib.WZW.DynkinType
