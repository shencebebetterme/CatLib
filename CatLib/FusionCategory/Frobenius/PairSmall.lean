/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:46:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairIndicator
public import CatLib.FusionCategory.Frobenius.PairGap

/-! # Excluding the two smallest surviving graded pairs -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
open IntrinsicSphericalization
namespace Perron
local notation "γ" => fusionUniversalGrading ℂ C
local notation "F" => fusionBasedRingData (C := C) ℂ
local notation "T" => BasedRingData.upperCentralSeries (F)


/-- In a weakly integral category of grading order two, a two-label
component satisfies divisibility below adjoint dimension 490. -/
theorem of_small_first_pair (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {x y : I} (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (ne : x ≠ y) (pair : piece C 1 x = {x,y})
    (weak : IsWeaklyIntegralFusion (C := C) ℂ) (small : mass f (T 1) < 490) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,B,g,n,d,pa,pb,pg,cop,miss,hn,dn,dv,dd,ab,hx,hy,ev,size⟩ :=
    first_pair_data s two ne pair weak fail
  have lower := first_pair_cutoff s two ne pair weak fail
  rw [size] at lower small
  have odd := odd_of_pair_failure s ne pair fail
  obtain ⟨rfl,rfl,cases⟩ := pair_gap pa pb pg cop miss hn dn dv dd ab
    (by exact_mod_cast lower) (by exact_mod_cast small)
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h := pair_indicator_test two ne pair odd weak (A := 3) (B := 2) (g := 24) (e := 2) (P := 13)
      pb (by decide) pg (by decide) (by decide) (by decide) (by decide) (by decide)
      rows_312 hx hy ev
    revert h
    decide
  have diff : f x ≠ f y := by
    intro h
    rw [h,hy] at hx
    norm_num at hx
  obtain ⟨sd⟩ := odd_pair_selfDual two pair odd diff
  exact no_witness_325 (class_witness two odd ne pair sd weak pa pb pg (by decide) hx hy ev)

end Perron
end CatLib.Frobenius.Tower
