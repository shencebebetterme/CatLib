/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:38:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.SpecializePoint
public import CatLib.FusionCategory.Frobenius.MarkedInertia.LeadingTerms

/-! # Two scales with specified leading terms
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Shrinking Filter Topology IsLocalRing PathGeometry Travel
open scoped unitInterval
variable {α : Type} {u : Ultrafilter α} {V : ValuationSubring ℂ}
    {k : Type} [Field k] {j : k →+* ResidueField V} {n : ℕ}
    {z : α → I → Space n} {Z : Set (Form n)} {c : Form n → k}

/-- A common factor may clear poles of all the forms, including at infinity. -/
structure Specified (u : Ultrafilter α) (V : ValuationSubring ℂ) (j : k →+* ResidueField V)
    (z : α → I → Space n) (Z : Set (Form n)) (c : Form n → k) : Prop where
  nonzero : ∀ d, c d ≠ 0
  factor : ∃ w d : α → I → ℂ, (∀ l t, d l t ≠ 0) ∧ (∀ l t, w l t ≠ 0) ∧ Converges u w 0 ∧
    ∀ b : Form n, Residual u V (fun l t =>
      form (z l t).val b * d l t / (if b ∈ Z then w l t else 1)) (j (c b))

theorem Specified.ratio (h : Specified u V j z Z c) (a b : Form n)
    (order : b ∈ Z → a ∈ Z) :
    Residual u V (fun l t => form (z l t).val a / form (z l t).val b)
      (j (leadingRatio Z c a b)) := by
  obtain ⟨w,p,q,nz,t,r⟩ := h.factor
  have d := (r a).div (r b) ((map_ne_zero j).mpr (h.nonzero b))
  apply Residual.congr (x := fun l t => (form (z l t).val a * p l t) /
    (form (z l t).val b * p l t)) _ (fun _ _ => mul_div_mul_right _ _ (q _ _))
  by_cases hb : b ∈ Z
  · simp only [leadingRatio,hb,order hb,ite_true,not_true_eq_false,and_false,ite_false,map_div₀] at d ⊢
    exact d.congr fun i s => div_div_div_cancel_right₀ (nz _ _) _ _
  by_cases ha : a ∈ Z
  · have m := d.mul (Residual.of_limit t)
    simp only [leadingRatio,hb,ha,ite_true,not_false_eq_true,and_self,ite_false,div_one,
      map_zero,mul_zero] at m ⊢
    exact m.congr fun i s => by rw [div_right_comm,div_mul_cancel₀ _ (nz _ _)]
  simpa only [leadingRatio,ha,hb,ite_false,div_one,false_and,map_div₀] using d

def ShrinksTo (V : ValuationSubring ℂ) (j : k →+* ResidueField V) (Z : Set (Form n))
    (c : Form n → k) {b : Space n} (γ : Path b b) : Prop :=
  ∃ (α : Type) (u : Ultrafilter α) (a : α → Space n)
    (d : ∀ i, Path (a i) (a i)), Specified u V j (fun i t => d i t) Z c ∧
      ∀ i, ∃ r : Path b (a i), Fills r (d i) γ r


variable {R B G : Type} [CommRing R] [CommRing B] [Algebra B ℂ] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {T : Subring R} {m : ℕ}
    {a : Form n → Rˣ} (val : ∀ b, (a b).val = form v b)
    (P : Realized m e v ρ (openBase e (weight a)) T)

include val in
theorem Specified.base_limits (sc : ∀ a, algebraMap B ℂ a ∈ V)
    (h : Specified u V j z Z c) {i : Choice (Form n)} (good : Priority Z i) :
    let _ := scalarTower P.params P.layer.le
    ∀ l : α → I → Point B T, (∀ j t, P.project (l j t) = z j t) →
    baseRing e (weight a) i ≤ limits u (fun j t => (l j t).hom.toRingHom) V := by
  intro _ l path
  apply Arrangement.generates
  · intro a
    exact ⟨algebraMap B T a,⟨_,sc a,fun t => by
      simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,AlgHom.commutes] using
        (tendsto_const_nhds (x := algebraMap B ℂ a) (f := (u : Filter α)))⟩,rfl⟩
  intro s b hb
  let x := (i s).val
  let d : T := ⟨_,P.layer.le (every a e x b)⟩
  obtain ⟨r,_,t⟩ := h.ratio x b (good s b hb)
  refine ⟨d,⟨r,r.property,fun q => ?_⟩,rfl⟩
  exact (t q).congr' (Eventually.of_forall fun j => by
    change _ = (l j (q j)).hom d
    rw [eval_ratio val P _ x b d rfl,path])


include val in
theorem Specified.ratio_point (h : Specified u V j z Z c) {d b : Form n}
    (order : b ∈ Z → d ∈ Z) :
    let _ := scalarTower P.params P.layer.le
    ∀ l : α → I → Point B T, (∀ i s, P.project (l i s) = z i s) →
    ∃ x : T, x.val = (a d / a b).val ∧
      Residual u V (fun i t => (l i t).hom.toRingHom x) (j (leadingRatio Z c d b)) := by
  intro _ l proj
  let x : T := ⟨_,P.layer.le (every a e d b)⟩
  refine ⟨x,rfl,(h.ratio d b order).congr ?_⟩
  intro i t
  change _ = (l i t).hom x
  rw [eval_ratio val P _ d b x rfl,proj]

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
