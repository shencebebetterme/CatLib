/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:56:16 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.Transport
public import CatLib.GroupTheory.Naidu.Labels
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Transport of multiplication constants from the fiber product -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

/-- Multiplication constants on the fiber product over the common quotient.
Only compatible pairs are used. The values away from the fiber product can
be chosen arbitrarily. -/
structure Fiber (π : G →* K) (q : B →* K) (ω : G → G → G → A) (θ : B → B → B → A) where
  val : B → G → B → G → A
  law (b c d : B) (g i j : G) (hb : π g = q b) (hc : π i = q c) (hd : π j = q d) :
    val c i d j * val b g (c*d) (i*j) * ω g i j =
      θ b c d * (val (b*c) (g*i) d j * val b g c i)

namespace Fiber

variable (p : Fiber π q ω θ)

/-- Change either of the two associator representatives. -/
def gauge {ω' : G → G → G → A} {θ' : B → B → B → A}
    {r : G → G → A} {s : B → B → A} (hr : IsAssociatorGauge ω ω' r)
    (hs : IsAssociatorGauge θ θ' s) : Fiber π q ω' θ' where
  val b g c i := p.val b g c i * r g i / s b c
  law b c d g i j hb hc hd := by
    have e := congrArg Additive.ofMul (p.law b c d g i j hb hc hd)
    rw [hr,hs] at e
    apply Additive.ofMul.injective
    simp only [associatorCoboundary,ofMul_mul,ofMul_div] at e ⊢
    linear_combination (norm := abel) e

variable (u : Section π)

/-- Transport the cochain from the stabilizer at 1 to the entire
action groupoid. The prism accounts for the change of three-cocycle. -/
def transport (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) :
    Biset π q ω θ where
  val y v w := p.val v.1 (u.arrow q y v) w.1 (u.arrow q (move π q y v) w) /
    u.correction q ω y v w
  law y v w z := by
    have e := congrArg Additive.ofMul
      (p.law v.1 w.1 z.1 _ _ _ (u.arrow_proj q y v) (u.arrow_proj q (move π q y v) w)
        (u.arrow_proj q (move π q (move π q y v) w) z))
    have f := congrArg Additive.ofMul (u.correction_law q h y v w z)
    apply Additive.ofMul.injective
    simp only [Section.arrow_mul,move_mul,Prod.fst_mul,ofMul_mul,ofMul_div] at e f ⊢
    linear_combination (norm := abel) e - f
  constant y := by
    have e (x : K) : move π q x 1 = x := by simp [move]
    have r (x : K) : u.arrow q x 1 = 1 := by simp [Section.arrow,e]
    simp only [Section.correction,prism,e,r,Prod.snd_one,n.left,n.middle]

def data (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (l : IsNormalizedAssociator θ) : Data π q ω θ := (p.transport u h n).data n l

theorem val_stabilizer (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (v w : B × G) (hv : π v.2 = q v.1) (hw : π w.2 = q w.1) :
    (p.transport u h n).val 1 v w = p.val v.1 v.2 w.1 w.2 := by
  have e : move π q 1 v = 1 := by simp [move,hv]
  have f : move π q 1 w = 1 := by simp [move,hw]
  simp [transport,Section.correction,prism,Section.arrow,e,f,u.unit,n.left,n.middle,n.right]

/-- The stabilizer pairing is the commutator of the two homogeneous
products in the fiber over the identity. -/
theorem pairing (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (l : IsNormalizedAssociator θ) (b : q.ker) (g : π.ker) :
    (p.data u h n l).pairing b g = p.val b.val 1 1 g.val / p.val 1 g.val b.val 1 := by
  change (p.transport u h n).mixed b.val 1 g.val = _
  have hb : π (1 : G) = q b.val := (map_one π).trans (show q b.val = 1 from b.property).symm
  have hg : π g.val = q 1 := (show π g.val = 1 from g.property).trans (map_one q).symm
  rw [Biset.mixed,← hb,map_one,mul_one,p.val_stabilizer u h n _ _ hb hg,
    p.val_stabilizer u h n _ _ hg hb]

theorem subgroup (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (l : IsNormalizedAssociator θ) (g i : π.ker) :
    (p.data u h n l).μ 1 g.val i.val = (p.val 1 g.val 1 i.val)⁻¹ := by
  change ((p.transport u h n).val 1 (1,g.val) (1,i.val))⁻¹ = _
  rw [p.val_stabilizer u h n _ _ (by exact (show π g.val = 1 from g.property).trans (map_one q).symm)
    (by exact (show π i.val = 1 from i.property).trans (map_one q).symm)]

end Fiber

end CatLib.Naidu
