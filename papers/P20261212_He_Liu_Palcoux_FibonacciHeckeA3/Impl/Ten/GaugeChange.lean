/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.GaugeData
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.GaugeRows

/-! # Simultaneous choice of the elementary bases

The 14 comparisons force each orbit parameter to be the inverse of
the change induced by a single assignment to the increasing edges.
We perform this change on the actual morphisms. The result is the
ordinary path presentation used for the rank-ten algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Gauge

open CategoryTheory MonoidalCategory MonoidalPreadditive Actions
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

universe u
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (D : Local H.e) (g : Weights)
    (eq : ∀ c r x, D.q c r (base c r x) * mon g (boundary c r (base c r x)) = 1)

private def left : LeftEdges H.e where
  into c x y := (mon g (edge c 0 x y) : ℂ) • D.L.into c x y
  out c x y := ((mon g (edge c 0 x y))⁻¹ : ℂˣ).val • D.L.out c x y
  split c x y p := by
    rw [Linear.smul_comp,Linear.comp_smul,D.L.split c x y p,← mul_smul,← Units.val_mul,
       mul_inv_cancel,Units.val_one,one_smul]

private def right : RightEdges H.e where
  into r x y := (mon g (edge r 1 x y) : ℂ) • D.R.into r x y
  out r x y := ((mon g (edge r 1 x y))⁻¹ : ℂˣ).val • D.R.out r x y
  split r x y p := by
    rw [Linear.smul_comp,Linear.comp_smul,D.R.split r x y p,← mul_smul,← Units.val_mul,
       mul_inv_cancel,Units.val_one,one_smul]

include eq in
private theorem canceled (inv : Bool) (c r : Color) (x x' y y' : Label)
    (a : rgt r x x') (b : y' ∈ fwd (some c) x') (d : y ∈ fwd (some c) x) (f : rgt r y y') :
    let k := mon g (ratio c r x x' y y')
    coeff D.q inv c r x x' y y' * (if inv then ↑k⁻¹ else (k : ℂ)) =
      coeff 1 inv c r x x' y y' := by
  dsimp only [coeff]
  rw [mon_ratio g c r x x' y y' a b d f]
  cases inv
  · simp only [Bool.false_eq_true,ite_false,Pi.one_apply,one_zpow]
    rw [mul_assoc,← Units.val_mul,← mul_zpow,eq,one_zpow]
  simp only [ite_true,Pi.one_apply,one_zpow]
  rw [mul_assoc,← Units.val_mul,← zpow_neg,← mul_zpow,eq,one_zpow]

private def change (eq : ∀ c r x, D.q c r (base c r x) * mon g (boundary c r (base c r x)) = 1) :
    Local H.e where
  L := left H D g
  R := right H D g
  q := 1
  front := by
    intro c r x x' y y' a b d f
    simp only [left,right,MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp,Linear.comp_smul,D.front c r x x' y y' a b d f,← mul_smul]
    rw [← canceled H D g eq false c r x x' y y' a b d f]
    simp only [Bool.false_eq_true,ite_false,ratio,mon_append,mon_neg,Units.val_mul]
    congr 1
    ring
  back := by
    intro c r x x' y y' a b d f
    simp only [left,right,MonoidalLinear.whiskerLeft_smul,MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp,Linear.comp_smul,D.back c r x x' y y' a b d f,← mul_smul]
    rw [← canceled H D g eq true c r x x' y y' a b d f]
    simp only [ite_true,ratio,mon_append,mon_neg,mul_inv,inv_inv,Units.val_mul]
    congr 1
    ring

include D in
/-- Local Fibonacci normal forms imply the single global presentation. -/
theorem of_local : Nonempty (Presentation H.e H.unit) := by
  obtain ⟨s,hs⟩ := normalize (weighted H D)
  let P := change H D s hs
  exact ⟨⟨P.R,ordinary (M := regular H.e H.unit P.R) (weighted H P)⟩⟩

end CatLib.MoritaClassification.RankTen.Path.Gauge
