/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:03:24 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.CyclicInflation
public import CatLib.FusionCategory.Pointed.DoubleCosetGrading

/-! # Failure of the first multiplier in Schauenburg (5.8) -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.Cyclic
open CategoryTheory MonoidalCategory TwistedGradedVec GroupTheoreticalCategory Inflation SubgroupMaps
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

section
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) (P : SubgroupDatum h)
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law

include n in
theorem character_one (M : D) (a : G) :
    inverseCharacter (P := P) M a 1 = Module.finrank ℂ (M.X.obj.obj ⟨a⟩) := by
  have r : a*(1 : P.H).val=(1 : P.H).val*a := by simp
  have t : transport M 1 r = LinearEquiv.refl ℂ _ := by
    apply LinearEquiv.ext
    intro z
    apply (transport M 1 r).injective
    have b := transport_comp M 1 1 r r z (by simp)
    simpa [doubleTheta, n.left, n.middle] using b
  rw [inverseCharacter, dite_eq_left r, t]
  let : Module.Finite ℂ (M.X.obj.obj ⟨a⟩) := M.X.property.2 a
  exact LinearMap.trace_id ℂ (M.X.obj.obj ⟨a⟩)

include n in
/-- For trivial H the simple indicator cannot vanish at a multiple of the order. -/
theorem sum_ne_zero (bot : P.H = ⊥) (M : D) (g : G) (hg : HasDegree M g)
    (m : ℤ) (e : g^m = 1) :
    (∑ x : P.H, term h P M m (g*x.val)) /
      (Fintype.card (stabilizerAt P.H g) : ℂ) ≠ 0 := by
  have : Subsingleton P.H := by rw [bot]; infer_instance
  let : Unique P.H := uniqueOfSubsingleton 1
  rw [Fintype.sum_unique, show (default : P.H).val = 1 from rfl, mul_one]
  apply div_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have p : g^(-m) ∈ P.H := by rw [zpow_neg, e, inv_one]; exact P.H.one_mem
  rw [term, dite_eq_left p, Subsingleton.elim (⟨_,p⟩ : P.H) 1, character_one h n P]
  let : Module.Finite ℂ (M.X.obj.obj ⟨g⟩) := M.X.property.2 g
  let : Nontrivial (M.X.obj.obj ⟨g⟩) := hg
  exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) (by exact_mod_cast
    (Module.finrank_pos (R := ℂ) (M := M.X.obj.obj ⟨g⟩)).ne')

end

/-- The trivial cocycle of the group of order five. -/
theorem five_cocycle : IsAssociatorCocycle (fun _ _ _ : C 5 => (1 : ℂˣ)) :=
  fun _ _ _ _ => by simp

def five : SubgroupDatum five_cocycle := ⟨⊥, fun _ _ => 1, fun _ _ _ => by simp⟩

theorem five_kernel : five.H ≤ (MonoidHom.id (C 5)).ker := bot_le

local notation "g₀" => (Multiplicative.ofAdd (2 : ZMod 5))
local notation "π₀" => MonoidHom.id (C 5)
local notation "w" => Inflation.cocycle five_cocycle (π₀) (twist_cocycle 1)
local notation "d" => Inflation.agree five_cocycle five (π₀) (normalized (root 5 ^ (-(1 : ℤ)))) five_kernel
local notation "Q" => Agree.datum five (w) (d)
local notation "E" => Agree.equivalence five (w) (d)
local notation "D" => GroupTheoreticalCategory five_cocycle five.H five.ψ five.law
local notation "D'" => GroupTheoreticalCategory (w) five.H five.ψ (SubgroupDatum.law (Q))

/-- A simple object of degree 2 modulo 5 has nonzero fifth indicator. Its image under
inflation by κ does not have the indicator claimed by the first equality of (5.8). -/
theorem printed_indicator_failure :
    ∃ (q : PivotalStructure (D)) (r : PivotalStructure (D')) (M : D),
      q.IsSpherical ∧ r.IsSpherical ∧ Simple M ∧ HasDegree M (g₀) ∧
      value five_cocycle five q M 4 ≠ 0 ∧
      value (w) (Q) r ((E).functor.obj M) 4 ≠
        (kappa (root 5) (g₀) (g₀)⁻¹ (g₀) : ℂˣ).val * value five_cocycle five q M 4 := by
  have n : IsNormalizedAssociator (fun _ _ _ : C 5 => (1 : ℂˣ)) :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨q,r,hq,hr,a⟩ := comparison five_cocycle n five (π₀)
    (twist_cocycle 1) (normalized _) five_kernel
  obtain ⟨i,hi,_⟩ :=
    (free_hasDegree (hω := five_cocycle) (hψ := five.law) (g₀)).constituent
  obtain ⟨b,z,_⟩ := a i.rep (g₀) hi 4
  have ord : orderOf (g₀) = 5 := by rw [order]; decide
  have nz : value five_cocycle five q i.rep 4 ≠ 0 := by
    rw [b]
    apply sum_ne_zero five_cocycle n five rfl _ _ hi
    rw [zpow_natCast]
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [ord])
  refine ⟨q,r,i.rep,hq,hr,inferInstance,hi,nz,?_⟩
  rw [z]
  intro bad
  have eq := mul_right_cancel₀ nz bad
  apply printed_multiplier_failure
  rw [ord, one_mul]
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  exact eq.symm

end CatLib.GroupIndicator.Cyclic
