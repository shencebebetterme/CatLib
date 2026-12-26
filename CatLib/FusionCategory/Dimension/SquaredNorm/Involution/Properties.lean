/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.SquaredNorm.Involution.
-/
module
/-
The double mate on the multiplicity spaces of a balanced object is an involution.
-/
public import CatLib.FusionCategory.Dimension.SquaredNorm.Involution

@[expose] public section
/-! # The double mate as an involution -/

open CategoryTheory MonoidalCategory

universe v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} [Fintype I]
variable {X : I → C} (Y : I → C) [∀ i, ExactPairing (X i) (Y i)] [∀ i, ExactPairing (Y i) (X i)]
variable {V : C} (V' : C) [ExactPairing V V'] [ExactPairing V' V]

variable (D : Decomp X V) (hX : IsFrame k X)

include hX

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The double mate of an inclusion in terms of the inclusions. -/
theorem twist_ι [DecidableEq I] (i : I) (a : Fin (D.m i)) :
    twist (X i) (Y i) V V' (D.ι i a) = ∑ b, theta' (k := k) Y V' D i a b • D.ι i b :=
  D.hom_eq_sum hX _

section balanced

variable (hbal : ∀ f : V ⟶ V, Pivotal.rightTrace V V' f = Pivotal.leftTrace V V' f)
  (hn : ∀ i, IsNormalized (X i) (Y i))
  (hd : ∀ i, Pivotal.rightTrace (X i) (Y i) (𝟙 (X i)) ≠ 0)

include D hbal hn hd

/-- When the two traces agree on `V`, the double mate is an involution of `X i ⟶ V`. -/
theorem twist_twist [DecidableEq I] (i : I) (f : X i ⟶ V) :
    twist (X i) (Y i) V V' (twist (X i) (Y i) V V' f) = f := by
  have key : ∀ a : Fin (D.m i),
      twist (X i) (Y i) V V' (twist (X i) (Y i) V V' (D.ι i a)) = D.ι i a := by
    intro a
    rw [twist_ι Y V' D hX i a, twist_sum]
    simp_rw [twist_smul, twist_ι Y V' D hX, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have : ∀ c, ∑ b, theta' (k := k) Y V' D i a b * theta' (k := k) Y V' D i b c =
        if a = c then 1 else 0 := by
      intro c
      rw [← theta'_mul_theta Y V' D hX i a c]
      exact Finset.sum_congr rfl fun b _ => by
        rw [theta_eq_theta' Y V' D hX hbal hn hd i b c]
    simp_rw [this]
    simp
  conv_lhs => rw [D.hom_eq_sum hX f]
  conv_rhs => rw [D.hom_eq_sum hX f]
  rw [twist_sum, twist_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [twist_smul, twist_smul, key]

end balanced

end SquaredNorm
