/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Vafa.Channels

import Mathlib.Tactic

/-! # The Anderson–Moore–Vafa property for ribbon fusion categories -/

@[expose] public section
noncomputable section

namespace CatLib.Vafa

open CatLib.FusionCenter

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

private theorem clear_channel_denominators {ι G : Type*} [Fintype ι] [CommGroup G]
    (x y z w : G) (θ : ι → G) (a b c : ι → ℕ)
    (hb : ∑ p, b p = ∑ p, a p) (hc : ∑ p, c p = ∑ p, a p)
    (h : (∏ p, (w / (θ p * z)) ^ a p) =
      (∏ p, (θ p / (x * z)) ^ b p) * (∏ p, (θ p / (y * z)) ^ c p)) :
    (x * y * z * w) ^ (∑ p, a p) = ∏ p, θ p ^ (a p + b p + c p) := by
  simp only [div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hb, hc, div_mul_div_comm, div_eq_div_iff_mul_eq_mul] at h
  simp only [mul_pow, pow_add, Finset.prod_mul_distrib]
  set N := ∑ p, a p
  apply mul_right_cancel (b := z ^ N)
  calc
    _ = _ := ?_
    _ = _ := h
    _ = _ := ?_
  all_goals simp only [mul_comm, mul_left_comm, mul_assoc]

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]

namespace Balanced
variable (r : BraidingTwist C)

/-- The four-label Anderson–Moore–Vafa equations for the actual simple twist scalars. -/
theorem category_equations {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    Equations (categoryTable k e) (fun a => twistUnit k r (e a)) := by
  let t := categoryTable k e
  have comm (a b c) : t a b c = t b a c := (Linear.homCongr k (Iso.refl (e c).rep)
    (β_ (e a).rep (e b).rep)).finrank_eq
  have assoc := (categoryTable_laws k e).assoc
  have cycle (a b c j) : ∑ p, channel t a b c j p = ∑ p, channel t b c a j p := by
    unfold channel
    rw [show ∑ p, t a b p * t p c j = ∑ p, t b c p * t a p j from assoc a b c j]
    exact Finset.sum_congr rfl fun p _ => by rw [comm a p j]
  intro i j m o
  apply clear_channel_denominators _ _ _ _ _ _ _ _
  · calc
      _ = ∑ p, channel t m j i o p := cycle i m j o
      _ = ∑ p, channel t j m i o p := Finset.sum_congr rfl fun p _ => by
        simp only [channel, comm m j p]
      _ = _ := (cycle i j m o).symm
  · exact (cycle i j m o).symm
  · have h := channel_determinants k r (e i) (e j) (e m) (e o)
    rw [← Equiv.prod_comp e, ← Equiv.prod_comp e, ← Equiv.prod_comp e] at h
    change (∏ p, channelScalar k r (e p) (e m) (e o) ^ channel t i j m o p) =
      (∏ p, channelScalar k r (e i) (e m) (e p) ^ channel t i m j o p) *
        ∏ p, channelScalar k r (e j) (e m) (e p) ^ channel t j m i o p
    refine h.trans ?_
    apply congrArg ((∏ p, channelScalar k r (e i) (e m) (e p) ^ channel t i m j o p) * ·)
    apply Finset.prod_congr rfl
    intro p _
    exact congrArg (_ ^ ·) (congrArg (t j m p * ·) (comm i p o))

end Balanced

variable (r : RibbonStructure C)

/-- The Vafa equations for the ribbon twist. -/
theorem category_equations {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    Equations (categoryTable k e) (fun a => twistUnit k r (e a)) :=
  Balanced.category_equations k r.toBraidingTwist e

/-- Every simple twist in a ribbon fusion category over an algebraically closed
field has finite order. -/
theorem twistUnit_isOfFinOrder (i : SimpleClass C) : IsOfFinOrder (twistUnit k r i) := by
  let e := (Fintype.equivFin (SimpleClass C)).symm
  have comm (a b c) : categoryTable k e a b c = categoryTable k e b a c :=
    (Linear.homCongr k (Iso.refl (e c).rep) (β_ (e a).rep (e b).rep)).finrank_eq
  have h := finiteOrder_of_equations _ (categoryTable_laws k e) comm (fun a => twistUnit k r (e a))
    (by intro a; simp only [Equiv.apply_symm_apply]; exact twistUnit_dual k r _) (category_equations k r e)
    (e.symm i)
  simpa only [Equiv.apply_symm_apply] using h

include k in
/-- Categorical finite order of the twist as an endomorphism of a simple object. -/
theorem simpleTwist_isOfFinOrder (i : SimpleClass C) :
    IsOfFinOrder (End.of (r.θ.hom.app i.rep)) := by
  let F := (algebraMap k (End i.rep)).toMonoidHom.comp (Units.coeHom k)
  have hs : F (twistUnit k r i) = End.of (r.θ.hom.app i.rep) := by
    apply End.ext
    change (algebraMap k (End i.rep) (twistScalar k r i)).asHom = _
    simpa [Algebra.algebraMap_eq_smul_one] using twistScalar_smul_id k r i
  exact hs ▸ F.isOfFinOrder (twistUnit_isOfFinOrder k r i)

end CatLib.Vafa
