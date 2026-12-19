/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:51:22 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorNormalization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Coset cochains for commuting actions of two pointed categories -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

/-- A normalized section of the quotient. -/
structure Section (π : G →* K) where
  rep : K → G
  proj (x : K) : π (rep x) = x
  unit : rep 1 = 1

namespace Section

def ofSurjective (s : Function.Surjective π) : Section π where
  rep x := if x = 1 then 1 else (s x).choose
  proj x := by
    split
    · next h => rw [map_one,h]
    · exact (s x).choose_spec
  unit := by simp

variable (u : Section π)

/-- The subgroup-valued cochain of the right coset section. -/
def κ (x : K) (g : G) : π.ker :=
  ⟨u.rep x * g * (u.rep (x * π g))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,u.proj,u.proj,mul_inv_cancel]⟩

theorem decompose (x : K) (g : G) :
    (u.κ x g).val * u.rep (x * π g) = u.rep x * g := inv_mul_cancel_right _ _

/-- Factor set of the original extension (23). -/
def factor (x y : K) : π.ker := u.κ x (u.rep y)

theorem factor_val (x y : K) :
    (u.factor x y).val = u.rep x * u.rep y * (u.rep (x*y))⁻¹ := by
  simp [factor,κ,u.proj]

end Section

/-- The three kinds of components of the coherence on the quotient bitransitive
set. The group G acts on the right and B acts on the left. The equations are
written in Naidu's right module convention, so δμ = ω. -/
structure Data (π : G →* K) (q : B →* K) (ω : G → G → G → A) (θ : B → B → B → A) where
  μ : K → G → G → A
  γ : B → K → G → A
  f : B → B → K → A
  moduleLaw (y : K) (g h i : G) :
    μ (y * π g) h i * μ y g (h*i) = ω g h i * (μ y (g*h) i * μ y g h)
  functorLaw (b : B) (y : K) (g h : G) :
    γ b y g * γ b (y * π g) h / γ b y (g*h) = μ (q b * y) g h / μ y g h
  productLaw (b c : B) (y : K) (g : G) :
    γ b (q c * y) g * γ c y g / γ (b*c) y g = f b c (y * π g) / f b c y
  associator (b c d : B) (y : K) :
    θ b c d = f b c (q d * y) * f (b*c) d y / (f b (c*d) y * f c d y)
  unit (b : B) : γ b 1 1 = 1

namespace Data

variable (t : Data π q ω θ)

/-- Rescale the components of each module functor independently. -/
def rescale (r : B → K → A) : Data π q ω θ where
  μ := t.μ
  γ b y g := t.γ b y g * r b y / r b (y * π g)
  f b c y := t.f b c y * r (b*c) y / (r b (q c * y) * r c y)
  moduleLaw := t.moduleLaw
  functorLaw b y g h := by
    rw [← t.functorLaw,map_mul,mul_assoc y]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  productLaw b c y g := by
    rw [mul_assoc (q c)]
    apply Additive.ofMul.injective
    have e := congrArg Additive.ofMul (t.productLaw b c y g)
    simp only [ofMul_div,ofMul_mul] at *
    linear_combination (norm := abel) e
  associator b c d y := by
    rw [t.associator b c d y,map_mul,← mul_assoc (q c),mul_assoc b]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  unit b := by simp [t.unit]

/-- Choose representatives trivial along the section. -/
def normalized (u : Section π) := t.rescale (fun b y => t.γ b 1 (u.rep y))

theorem normalized_rep (u : Section π) (b : B) (y : K) :
    (t.normalized u).γ b 1 (u.rep y) = 1 := by
  simp [normalized,rescale,u.proj,u.unit,t.unit]

theorem normalized_ker (u : Section π) (b : B) (h : π.ker) :
    (t.normalized u).γ b 1 h.val = t.γ b 1 h.val := by
  simp [normalized,rescale,show π h.val = 1 from h.property]

/-- The scalar in the normalized formula (25). -/
def scalar (u : Section π) (b c d : B) : A :=
  (t.normalized u).γ b (q c) (u.rep (q d))

theorem ratio (u : Section π) (b c : B) (y : K) :
    (t.normalized u).γ b (q c) (u.rep y) =
      (t.normalized u).f b c y / (t.normalized u).f b c 1 := by
  simpa only [mul_one,one_mul,u.proj,normalized_rep,div_one] using
    (t.normalized u).productLaw b c 1 (u.rep y)

/-- Normalizing the multiplication maps at 1 changes the associator
by one explicit two-cochain. -/
theorem scalar_gauge (u : Section π) :
    IsAssociatorGauge θ (t.scalar u) (fun b c => ((t.normalized u).f b c 1)⁻¹) := by
  intro b c d
  rw [(t.normalized u).associator b c d 1,mul_one,scalar,ratio,associatorCoboundary]
  apply Additive.ofMul.injective
  simp only [ofMul_div,ofMul_mul,ofMul_inv]
  abel

theorem scalar_cocycle (u : Section π) (hθ : IsAssociatorCocycle θ) :
    IsAssociatorCocycle (t.scalar u) := by
  intro a b c d
  have h := hθ a b c d
  simp only [t.scalar_gauge u _ _ _] at h
  apply Additive.ofMul.injective
  have e := congrArg Additive.ofMul h
  simp only [associatorCoboundary,ofMul_mul,ofMul_div,ofMul_inv,mul_assoc] at e ⊢
  linear_combination (norm := abel) e

end Data

end CatLib.Naidu
