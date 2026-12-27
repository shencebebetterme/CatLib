/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:36:57 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Sixteen.KitaevSymbols
public import CatLib.FusionCategory.ModularExtension.Minimal.ByCharge

/-!
# Odd indices in the sixteen-fold way

An odd charge index determines both signs uniquely. The eight solutions
are obtained with indices `-7, -5, -3, -1, 1, 3, 5, 7`. In particular the
spin of the Ising object fixes all the symbols in the standard gauge.

The statement follows quantum-topology 4934c65, R0489, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.Sixteen.Kitaev
open FSymbol
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "𝟙ᵢ" => (some 1 : IsingLabel)
local notation "ψ" => isingFermion
local notation "σ" => (none : IsingLabel)
local notation "N" => (TambaraYamagami.fusion (A := Multiplicative (ZMod 2)))

/-- Kitaev's triples. The phase is automatically of norm one. -/
def solutions : Set (ℂ × ℂ × ℂ) :=
  {(θ,α,κ) | α ^ 2 = 1 ∧ κ ^ 2 = 1 ∧ Pentagon (associator κ) ∧
    HexagonForward (associator κ) (exchange θ α κ) ∧
    ∃ R', IsInverseBraiding N (exchange θ α κ) R' ∧ HexagonForward (associator κ) R'}

variable {θ α κ : ℂ} {n : ℤ}

theorem mem_iff : (θ, α, κ) ∈ solutions ↔
    α ^ 2 = 1 ∧ κ ^ 2 = 1 ∧ θ ^ 2 = κ * Complex.exp (Complex.I * α * Real.pi / 4) :=
  ⟨fun ⟨a,k,e⟩ => ⟨a,k,(coherent_iff a k).mp e⟩, fun ⟨a,k,e⟩ => ⟨a,k,(coherent_iff a k).mpr e⟩⟩

theorem phase_data (h : (θ, α, κ) ∈ solutions) :
    θ ^ 8 = -1 ∧ θ ^ 4 = Complex.I * α ∧ κ / (Real.sqrt 2 : ℂ) = isingTau θ := by
  obtain ⟨a,k,e⟩ := mem_iff.mp h
  exact (phase_iff a k).mp e

theorem norm_phase (h : (θ, α, κ) ∈ solutions) : ‖θ‖ = 1 :=
  norm_eq_one_of_pow_eight (phase_data h).1

theorem signs_unique {α' κ' : ℂ} (h : (θ, α, κ) ∈ solutions) (h' : (θ, α', κ') ∈ solutions) :
    α = α' ∧ κ = κ' := by
  obtain ⟨_,a,k⟩ := phase_data h
  obtain ⟨_,a',k'⟩ := phase_data h'
  exact ⟨mul_left_cancel₀ Complex.I_ne_zero (a.symm.trans a'),
    ((div_eq_iff ofReal_sqrt_two_ne_zero).mp k).trans
      ((div_eq_iff ofReal_sqrt_two_ne_zero).mp k').symm⟩

/-- Spin at index `n`, matching the half-integer charge convention. -/
def phase (n : ℤ) := Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8)

theorem phase_eq (n : ℤ) : phase n = Complex.exp (Complex.I * Real.pi * n / 8) := by
  unfold phase
  congr 1
  ring

theorem phase_eq_iff (m n : ℤ) : phase m = phase n ↔ m ≡ n [ZMOD 16] := by
  rw [phase, phase, HalfCharges.phase_int, HalfCharges.phase_int, eq_comm,
    HalfCharges.phase_eq_iff, Int.modEq_iff_dvd]

/-- Kitaev's closed formula for the exchange sign and the indicator. -/
def triple (n : ℤ) : ℂ × ℂ × ℂ :=
  (phase n, (-1) ^ ((n - 1) / 2), (-1) ^ ((n ^ 2 - 1) / 8))

private theorem sq_sign (m : ℤ) : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
  rw [neg_one_zpow_eq_ite]
  split <;> norm_num

private theorem phase_signs (odd : Odd n) :
    phase n ^ 2 = (-1 : ℂ) ^ ((n ^ 2 - 1) / 8) *
      Complex.exp (Complex.I * (-1 : ℂ) ^ ((n - 1) / 2) * Real.pi / 4) := by
  obtain ⟨m,rfl⟩ := odd
  obtain ⟨j,h⟩ : ∃ j, m = 2 * j ∨ m = 2 * j - 1 := by
    exact ⟨(m + 1) / 2, by omega⟩
  have neg (a : ℤ) (p : a = 2 * j ^ 2 + j ∨ a = 2 * j ^ 2 - j) :
      (-1 : ℂ) ^ a = (-1) ^ j := by
    rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
    exact if_congr (by rw [even_iff_two_dvd, even_iff_two_dvd]; omega) rfl rfl
  have power : (-1 : ℂ) ^ j = Complex.exp (j * (Real.pi * Complex.I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [phase_eq, ← Complex.exp_nat_mul, show (2 * m + 1 - 1) / 2 = m by omega]
  rcases h with rfl|rfl <;> first
    | rw [neg _ (Or.inl (by
        rw [show (2 * (2 * j) + 1) ^ 2 - 1 = 8 * (2 * j ^ 2 + j) by ring]
        omega)), Even.neg_one_zpow (show Even (2 * j) from ⟨j,by ring⟩)]
    | rw [neg _ (Or.inr (by
        rw [show (2 * (2 * j - 1) + 1) ^ 2 - 1 = 8 * (2 * j ^ 2 - j) by ring]
        omega)), Odd.neg_one_zpow (show Odd (2 * j - 1) from ⟨j-1,by ring⟩)]
  all_goals
    rw [power, ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem triple_mem (odd : Odd n) : triple n ∈ solutions :=
  mem_iff.mpr ⟨sq_sign _, sq_sign _, phase_signs odd⟩

/-- Topological spin determines the whole solution. -/
theorem spin_iff (odd : Odd n) :
    ((θ,α,κ) ∈ solutions ∧
      (exchange θ α κ σ σ 𝟙ᵢ + exchange θ α κ σ σ ψ) / (Real.sqrt 2 : ℂ) = phase n) ↔
      (θ,α,κ) = triple n := by
  have h := triple_mem odd
  constructor
  · rintro ⟨s,e⟩
    obtain ⟨a,k,f⟩ := mem_iff.mp s
    rw [(spin a k f).2.2] at e
    subst θ
    obtain ⟨ha,hk⟩ := signs_unique s h
    rw [ha,hk]
    rfl
  · intro he
    rw [triple, Prod.mk.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    obtain ⟨a,k,f⟩ := mem_iff.mp h
    exact ⟨h,(spin a k f).2.2⟩

theorem triple_eq_iff {m : ℤ} (hm : Odd m) (hn : Odd n) :
    triple m = triple n ↔ m ≡ n [ZMOD 16] := by
  rw [← phase_eq_iff]
  refine ⟨fun e => congrArg Prod.fst e, fun h => ?_⟩
  have a := triple_mem hm
  unfold triple at a ⊢
  rw [h] at a ⊢
  obtain ⟨ha,hk⟩ := signs_unique a (triple_mem hn)
  rw [ha,hk]

theorem exists_odd (h : (θ, α, κ) ∈ solutions) :
    ∃ n : ℤ, Odd n ∧ (θ,α,κ) = triple n := by
  have e := (phase_data h).1
  obtain ⟨i,_,p⟩ := Ising.ζ_primitive.eq_pow_of_pow_eq_one
    (show θ ^ 16 = 1 by rw [show 16 = 8 * 2 by decide, pow_mul, e]; norm_num)
  have o : Odd (i : ℤ) := by
    rw [← Int.not_even_iff_odd, ← HalfCharges.phase_pow_eight, zpow_natCast, p, e]
    norm_num
  have t : phase i = θ := by rw [phase, HalfCharges.phase_int, zpow_natCast, p]
  obtain ⟨a,k,f⟩ := mem_iff.mp h
  exact ⟨i,o,(spin_iff o).mp ⟨h,(spin a k f).2.2.trans t.symm⟩⟩

/-- There are eight solutions, in bijection with the eighth roots of `-1`. -/
theorem card_solutions : solutions.ncard = 8 := by
  have b : Function.Bijective (fun x : solutions =>
      (⟨x.val.1, (phase_data x.property).1⟩ : {θ : ℂ // θ ^ 8 = -1})) := by
    constructor
    · rintro ⟨⟨θ,α,κ⟩,s⟩ ⟨⟨θ',α',κ'⟩,s'⟩ e
      have eq : θ = θ' := congrArg Subtype.val e
      subst θ'
      obtain ⟨rfl,rfl⟩ := signs_unique s s'
      rfl
    · rintro ⟨θ,t⟩
      obtain ⟨α,κ,a,k,e⟩ := phase_exists t
      exact ⟨⟨(θ,α,κ),mem_iff.mpr ⟨a,k,e⟩⟩, rfl⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective _ b)]
  exact MinimalExtension.card_kinds.1

/-- The eight triples of Kitaev's table, from the eight odd residues. -/
theorem table :
    solutions = {(phase (-7),1,1), (phase (-5),-1,-1), (phase (-3),1,-1),
      (phase (-1),-1,1), (phase 1,1,1), (phase 3,-1,-1), (phase 5,1,-1), (phase 7,-1,1)} := by
  let s : Set ℤ := {-7,-5,-3,-1,1,3,5,7}
  have mem (j : ℤ) : j ∈ s ↔ Odd j ∧ -7 ≤ j ∧ j ≤ 7 := by
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff, Int.odd_iff]
    omega
  have cover : solutions = triple '' s := by
    ext ⟨θ,α,κ⟩
    constructor
    · intro h
      obtain ⟨j, o, e⟩ := exists_odd h
      let i := (j + 8) % 16 - 8
      have c : i ≡ j [ZMOD 16] := by unfold i; exact (by omega : ((j + 8) % 16 - 8) % 16 = j % 16)
      have m : i ∈ s := by
        rw [mem, Int.odd_iff]
        rw [Int.odd_iff] at o
        unfold i
        omega
      exact ⟨i, m, ((triple_eq_iff ((mem i).mp m).1 o).mpr c).trans e.symm⟩
    · rintro ⟨j, m, e⟩
      rw [← e]
      exact triple_mem ((mem j).mp m).1
  rw [cover]
  norm_num [s, Set.image_insert_eq, triple]

open CategoryTheory FusionCenter

/-- The categorical classification at an odd index is realized by the actual
Kitaev associator and exchange matrices at that index. -/
theorem isStandard_of_charge {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] {ι : SVec ℂ ⥤ C} [ι.Braided] (h : IsMinimalExtension ι)
    {r : RibbonStructure C} (hr : PositiveRibbon r) (odd : Odd n)
    (e : multiplicativeCentralCharge r = phase n) :
    IsStandard N (associator ((-1) ^ ((n ^ 2 - 1) / 8)))
      (exchange (phase n) ((-1) ^ ((n - 1) / 2)) ((-1) ^ ((n ^ 2 - 1) / 8))) 𝟙ᵢ ψ ι := by
  obtain ⟨t, a, k⟩ := phase_data (triple_mem odd)
  rw [exchange_eq t a k, associator, k, ← e]
  exact (h.ising_of_odd hr e odd).1

end CatLib.TensorCategory.Sixteen.Kitaev
