module

public import CatLib.TQFT.HandleSpectrum

/-!
# Higher-genus Verlinde formula

For the surface state space `V(g,L)` take the tensor-unit multiplicity of
the actual ordered tensor of handles and labels. Fourier inversion and the
handle spectrum first give a formula without a square root. Choosing
`D² = K` recovers the usual expression with `s = S / D`. See
Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§5.5, and Turaev, *Quantum Invariants of Knots and 3-Manifolds*, IV.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.ModularFunctor
open FusionCenter GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "d" => ribbonSimpleDimensionOver k r
local notation "K" => ∑ i : L, d i ^ 2
local notation "χ" => hopfLinkCharacterOver k r
local notation "u" => fusionUnitClass (C := C) k

/-- The choice `D² = K` enters only through the rescaling `sᵢⱼ = Sᵢⱼ / D`. -/
def surfaceS (D : k) : Matrix L L k := Matrix.of fun i j => S i j / D

variable (hm : r.IsModular k)
include hm

/-- The Verlinde formula for arbitrary object labels, before choosing
a square root of the global dimension. -/
theorem block_finrank (g : ℕ) (V : List C) :
    (Module.finrank k (block k C g V) : k) =
      ∑ a : L, (d a ^ 2 / K) * (K / d a ^ 2) ^ g *
        (V.map fun X => χ a (of X)).prod := by
  let T := word (List.replicate g (handle k C) ++ V)
  refine (finrank_invariants_of_characters k r hm T).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold T
  rw [of_prepend, map_mul, map_pow, handle_character k r hm, map_list_prod, List.map_map]
  simp only [Function.comp_def, div_eq_mul_inv]
  ring

/-- On a closed surface the handle eigenvalues have exponent `g−1`. -/
theorem closed_finrank (g : ℕ) :
    (Module.finrank k (block k C g []) : k) =
      ∑ a : L, (K / d a ^ 2) ^ ((g : ℤ) - 1) := by
  rw [block_finrank k r hm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : K / d a ^ 2 ≠ 0 := div_ne_zero (ribbonGlobalDimension_ne_zero_over k r hm)
    (pow_ne_zero _ (ribbonDimension_ne_zero_over k r a))
  rw [zpow_sub₀ h, zpow_natCast, zpow_one, div_eq_mul_inv _ (K / d a ^ 2), inv_div]
  simp [mul_comm]

variable (D : k) (hD : D ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)
local notation "s" => surfaceS k r D
include hD

/-- No vacuum entry in the scaled matrix vanishes. -/
theorem surfaceS_vacuum_ne_zero (a : L) : s u a ≠ 0 := by
  have nz : D ≠ 0 := by
    intro h
    exact ribbonGlobalDimension_ne_zero_over k r hm (by rw [← hD, h, zero_pow (by decide)])
  change S u a / D ≠ 0
  rw [sMatrix_vacuum_over]
  exact div_ne_zero (ribbonDimension_ne_zero_over k r a) nz

private theorem channel_formula (g : ℕ) (A : List L) (a : L) :
    (d a ^ 2 / K) * (K / d a ^ 2) ^ g *
        ((A.map SimpleClass.rep).map fun X => χ a (of X)).prod =
      s u a ^ ((2 : ℤ) - 2 * g - A.length) * (A.map fun i => s i a).prod := by
  have h := surfaceS_vacuum_ne_zero k r hm D hD a
  have h0 : s u a = d a / D := by
    change S u a / D = _
    rw [sMatrix_vacuum_over]
  have sqv : (s u a) ^ 2 = d a ^ 2 / K := by rw [h0, div_pow, hD]
  induction A with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one, List.length_nil, Nat.cast_zero, sub_zero]
    rw [zpow_sub₀ h, zpow_mul, zpow_natCast, zpow_ofNat, sqv,
      div_eq_mul_inv _ ((_ / _) ^ g), ← inv_pow, inv_div]
  | cons i A ih =>
    have hd : D ≠ 0 := by
      intro hz
      exact h (by rw [h0, hz, div_zero])
    have ratio : χ a (of i.rep) = s i a / s u a := by
      rw [hopfLinkCharacter_simple_over, h0, r.sMatrix_comm k a i]
      change _ = (S i a / D) / (d a / D)
      rw [div_div_div_cancel_right₀ hd]
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, mul_right_comm, ih, ratio, ← sub_sub, zpow_sub₀ h _ 1, zpow_one]
    ring

/-- Generalized Verlinde formula for the categorical genus-`g` block with
ordered outgoing simple labels. Incoming circles use the dual simple class. -/
theorem verlinde (g : ℕ) (A : List L) :
    (Module.finrank k (block k C g (A.map SimpleClass.rep)) : k) =
      ∑ a : L, s u a ^ ((2 : ℤ) - 2 * g - A.length) * (A.map fun i => s i a).prod := by
  rw [block_finrank k r hm]
  exact Finset.sum_congr rfl fun a _ => channel_formula k r hm D hD g A a

end CatLib.ModularFunctor
