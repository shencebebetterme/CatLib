/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:52:22 +08:00
-/
module

public import CatLib.Modular.WZW.MaximalHeight

/-! # Type-one modules with arbitrary dominant top degree

Every fundamental weight gives a finite simple type-one module at
positive levels, including nodes outside the alcove. Tensoring these
modules realizes every dominant degree as the only degree of maximal
height. The resulting tensor need not be simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)
local notation "I" => Fin t.rank
local notation "D₀" => t.quantumDatum k

/-- All fundamental weights, even when their comarks exceed the level. -/
theorem realizable_fundamental (hk : 1 ≤ k) (i : I) :
    Realizable (D₀) (Pi.single i 1) := by
  cases t with
  | A n hn =>
    let a : Weight (.A n hn) k := ⟨Pi.single i 1, by
      simpa [level, comark, Pi.single_apply] using hk⟩
    exact a.realizable_A
  | B _ hn => exact realizable_fundamental_B hn i
  | C _ hn => exact realizable_fundamental_C hn hk i
  | D _ hn => exact realizable_fundamental_D hn hk i
  | E₆ => exact realizable_fundamental_E₆ hk i
  | E₇ => exact realizable_fundamental_E₇ hk i
  | E₈ => exact realizable_fundamental_E₈ k i
  | F₄ => exact realizable_fundamental_F₄ k i
  | G₂ => exact realizable_fundamental_G₂ k i

theorem realizable_labels (hk : 1 ≤ k) (a : I → ℕ) : Realizable (D₀) a := by
  have e : (∑ i, a i • (Pi.single i 1 : I → ℕ)) = a := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← e]
  apply Realizable.sum
  exact fun i _ => (t.realizable_fundamental k hk i).nsmul _

variable {t k}

private theorem proj_strict {a : Fin t.rank → ℕ} {X : t.WeightModules k} {x : X.obj.V}
    (h : GradedHighest a X x) {f : t.restricted k} (hf : f ∈ rootPart (D₀) .neg)
    (b : I → ℤ) (hb : t.height (fun i => (a i : ℤ)) ≤ t.height b)
    (hne : (fun i => (a i : ℤ)) ≠ b) : X.p.proj b (X.obj.ρ f x) = 0 := by
  let d : I → ℤ := fun i => (a i : ℤ)
  revert b
  refine rootPart_induction (D₀) .neg (P := fun g => ∀ b, t.height d ≤ t.height b →
    d ≠ b → X.p.proj b (X.obj.ρ g x) = 0) hf ?_ ?_ ?_ ?_
  · intro b _ ne
    rw [map_one, Module.End.one_apply]
    have e := X.p.projectors.apply_of_mem (b := d) ⟨x,h.proj⟩ b
    rwa [ite_eq_right ne] at e
  · intro r f ih b hb ne
    rw [map_smul, LinearMap.smul_apply, map_smul, ih _ hb ne, smul_zero]
  · intro f g ih ig b hb ne
    rw [map_add, LinearMap.add_apply, map_add, ih _ hb ne, ig _ hb ne, add_zero]
  · intro i n f ih b hb ne
    by_cases hn : n = 0
    · rw [hn, dp_zero, one_mul]
      exact ih b hb ne
    have he : t.height d < t.height (b - displacement (D₀) .neg i n) := by
      rw [map_sub]
      have := t.height_lower k i n (Nat.pos_of_ne_zero hn)
      omega
    rw [map_mul, Module.End.mul_apply, WeightModule.proj_dp,
      ih _ he.le (fun e => he.ne (congrArg t.height e)), map_zero]

/-- Occurrence and uniqueness of the degree of maximal height. -/
def ProbeTop (X : t.TypeOneModules k) (a : I → ℤ) : Prop :=
  (∃ i, X.obj.p.degree i = a) ∧
    ∀ i, t.height a ≤ t.height (X.obj.p.degree i) → X.obj.p.degree i = a

namespace ProbeTop
variable {X Y : t.TypeOneModules k} {a b : Fin t.rank → ℤ}

theorem le (h : ProbeTop X a) (i : X.obj.Index) : t.height (X.obj.p.degree i) ≤ t.height a := by
  by_contra! he
  exact he.ne (congrArg t.height (h.2 i he.le).symm)

theorem tensor (h : ProbeTop X a) (g : ProbeTop Y b) : ProbeTop (X ⊗ Y) (a+b) := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨j,hj⟩ := g.1
  refine ⟨⟨(i,j), congrArg₂ (· + ·) hi hj⟩, ?_⟩
  rintro ⟨u,v⟩ e
  change t.height (a+b) ≤ t.height (X.obj.p.degree u + Y.obj.p.degree v) at e
  rw [map_add, map_add] at e
  have := h.le u
  have := g.le v
  exact congrArg₂ (· + ·) (h.2 u (by omega)) (g.2 v (by omega))

theorem simple [Simple X.obj] {m : Fin t.rank → ℕ} {x : X.obj.obj.V}
    (hx : GradedHighest m X.obj x) (hn : ∀ i, quantumFactorial ((D₀).param i) (m i) ≠ 0) :
    ProbeTop X (fun i => (m i : ℤ)) := by
  refine ⟨degree_of_proj X hx.proj hx.ne_zero, ?_⟩
  intro i hi
  obtain ⟨r,hr⟩ := X.obj.cyclic hx.proj hx.ne_zero (X.obj.p.basis i)
  obtain ⟨f,hf,e⟩ := hx.toBoundedHighest.negative_action _ _ hn r
  by_contra ne
  have hp := proj_strict hx hf _ hi (Ne.symm ne)
  rw [e, hr, WeightBasis.proj_basis, ite_eq_left rfl] at hp
  exact X.obj.p.basis.ne_zero i hp

end ProbeTop

variable (t k)

theorem exists_fundamental_probe (hk : 1 ≤ k) (i : I) :
    ∃ X : t.TypeOneModules k, ProbeTop X (Pi.single i 1) := by
  let h := t.realizable_fundamental k hk i
  have hn : ∀ j, quantumFactorial ((D₀).param j) ((Pi.single i 1 : I → ℕ) j) ≠ 0 := by
    intro j
    by_cases e : j = i
    · subst j
      rw [Pi.single_eq_same, quantumFactorial_succ, quantumFactorial_zero,
        show ((0+1 : ℕ) : ℤ) = 1 by rfl, quantumInteger_one, one_mul]
      exact one_ne_zero
    rw [Pi.single_eq_of_ne e, quantumFactorial_zero]
    exact one_ne_zero
  let X : t.TypeOneModules k := ⟨h.integralSimpleModule hn,h.integralSimpleModule_integral hn⟩
  let : Simple X.obj := h.simple_integralSimpleModule hn
  have he : (Pi.single i 1 : I → ℤ) = fun j => ((Pi.single i 1 : I → ℕ) j : ℤ) := by
    ext j
    simp [Pi.single_apply]
  rw [he]
  exact ⟨X, ProbeTop.simple (X := X) (h.integralSimpleModule_highest hn) hn⟩

/-- Tensor powers and products give a probe for any dominant degree. -/
theorem exists_probe (hk : 1 ≤ k) (a : I → ℤ) (ha : ∀ i, 0 ≤ a i) :
    ∃ X : t.TypeOneModules k, ProbeTop X a := by
  let P := fun b => ∃ X : t.TypeOneModules k, ProbeTop X b
  have hz : P 0 := ⟨𝟙_ (t.TypeOneModules k), ⟨(),rfl⟩, fun _ _ => rfl⟩
  have hadd {b c : I → ℤ} (hb : P b) (hc : P c) : P (b+c) := by
    obtain ⟨X,hX⟩ := hb
    obtain ⟨Y,hY⟩ := hc
    exact ⟨X ⊗ Y, hX.tensor hY⟩
  have hn (i : I) (n : ℕ) : P (n • Pi.single i 1) := by
    induction n with
    | zero => rw [zero_smul]; exact hz
    | succ n ih =>
      rw [succ_nsmul]
      exact hadd ih (t.exists_fundamental_probe k hk i)
  have hsum (s : Finset I) : P (∑ i ∈ s, (a i).toNat • Pi.single i 1) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact hz
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hadd (hn _ _) ih
  have he : (∑ i, (a i).toNat • (Pi.single i 1 : I → ℤ)) = a := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, ha j]
  exact he ▸ hsum Finset.univ

end CatLib.WZW.DynkinType
