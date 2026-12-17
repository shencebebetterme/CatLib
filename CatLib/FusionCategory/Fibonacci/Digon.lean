/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:55:21 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Channels

/-! # The digon interchange matrix

For a two-vertex joint orbit, the loop equation of each generator fixes
one row of the mixed recoupling matrix. Together they force the
increasing-return coefficient to be the square of the trivalent
coefficient. This gives the seven path entries without an extra
compatibility assumption between the generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

variable {X Y m n p q : C}

namespace Digon

variable {l : Left X m n} {r : Right Y m n} {k : ℂˣ}

theorem moveR (h : Slide l.up r.up l.loop r.loop k) :
    viaL l.down r.up = (alpha * (k : ℂ)^2) • viaR r.down l.up +
      (alpha * (k : ℂ)) • viaR r.loop l.loop := by
  have a := congrArg ((k : ℂ) • ·) (stayL h)
  rw [smul_add,smul_smul,Units.mul_inv,one_smul,smul_smul] at a
  have e : viaL l.down r.up = (k : ℂ) • viaR r.loop l.loop +
      ((k : ℂ)*alpha) • viaL l.loop r.loop := by
    rw [a,add_assoc,← add_smul,mul_neg,neg_add_cancel,zero_smul,add_zero]
  rw [e,stayR h,smul_add,smul_smul,smul_smul,← add_assoc,add_comm ((k : ℂ) • _),
    add_assoc,← add_smul]
  have eq : (k : ℂ) + k * alpha * -alpha = alpha * (k : ℂ) := by
    linear_combination -(k : ℂ) * alpha_id
  rw [eq,show (k : ℂ) * alpha * k = alpha * (k : ℂ)^2 by ring]

theorem of_equations {l : Edge (X ⊗ m) n} {r : Edge (m ⊗ Y) p}
    {s : Edge (X ⊗ p) q} {t : Edge (n ⊗ Y) q} {a b : ℂ}
    (f : viaR r s ≫ outL l t = a • 𝟙 q)
    (g : viaL l t ≫ outR r s = b • 𝟙 q) : Entry l r s t a b := by
  constructor
  · simpa only [viaR,outL,Category.assoc] using f
  · simpa only [viaL,outR,Category.assoc] using g

theorem block [Simple m] [Simple n] (apart : ∀ f : m ⟶ n, f = 0)
    (h : Slide l.up r.up l.loop r.loop k)
    (g : Slide l.up r.up l.down r.down (k^2)) : Digon l r k := by
  have e : viaR r.down l.up = (alpha * (↑(k⁻¹) : ℂ)^2) • viaL l.down r.up +
      (alpha * (↑(k⁻¹) : ℂ)) • viaL l.loop r.loop := by
    have e := moveL h g
    rw [← inv_pow,sq,Units.val_mul,mul_assoc _ _ (k : ℂ),mul_assoc,Units.inv_mul,mul_one] at e
    simpa only [sq] using e
  have a := g.entry
  rw [← inv_pow,sq,Units.val_mul,sq,Units.val_mul] at a
  refine ⟨by simpa only [sq] using a,h.entry,(unitL h g).entry,?_,?_,?_,?_⟩
  all_goals
    apply of_equations
    · first | rw [e] | rw [stayL h]
      simp only [Preadditive.add_comp,Linear.smul_comp,LL,LL10 l r apart,LL01 l r apart,
        smul_zero,add_zero,zero_add]
    · first | rw [moveR h] | rw [stayR h]
      simp only [Preadditive.add_comp,Linear.smul_comp,RR,RR10 l r apart,RR01 l r apart,
        smul_zero,add_zero,zero_add]

end Digon

/-- The mixed Fibonacci block of a joint orbit with common lower
simple `m` and common higher simple `n`. -/
theorem digon (l : Left X m n) (r : Right Y m n) [Simple m] [Simple n]
    (apart : ∀ f : m ⟶ n, f = 0) : ∃ k, Digon l r k := by
  obtain ⟨⟨j,g⟩,⟨k,h⟩⟩ := Digon.starts l r apart
  have e := Digon.scalar apart h g
  subst j
  exact ⟨k,Digon.block apart h g⟩

end CatLib.Fibonacci
