/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:16:28 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Rotation
import CatLib.GroupTheory.AbelianThirdCohomology

/-! # Alternating multipliers for triality

An alternating bicharacter of the Klein four group is two-torsion
and fixed by triality. A crossed homomorphism from the order-three
group to this group of bicharacters must therefore vanish.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open LowRankPointed AbelianThreeCocycle
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {A : Type*} [CommGroup A]

private theorem alternating (j : Klein → Klein → A)
    (c : ∀ a b t, j a b * j (a*b) t = j b t * j a (b*t))
    (r : Klein → Klein → A) (e : ∀ a b, r a b = j b a / j a b) :
    (∀ a b, r a b ^ 2 = 1) ∧ ∀ g a b, r (rotate g a) (rotate g b) = r a b := by
  have one : associatorCoboundary j = 1 := by
    funext a b t
    rw [associatorCoboundary,mul_comm (j (a*b) t),c,div_self']
    rfl
  have law := (boundary Klein A j).property
  change Laws (associatorCoboundary j) (fun a b => j b a / j a b) at law
  rw [one,← show r = _ from funext fun a => funext (e a)] at law
  obtain ⟨l,h⟩ := (laws_one_iff_bicharacter r).mp law
  have left (a : Klein) : r 1 a = 1 := by simpa using (l 1 1 a).symm
  have right (a : Klein) : r a 1 = 1 := by simpa using (h a 1 1).symm
  have d (a : Klein) : r a a = 1 := by rw [e,div_self']
  have sqr (a b : Klein) : r a b ^ 2 = 1 := by
    rw [sq,← l,← sq,Klein.square,left]
  have sym (a b : Klein) : r b a = r a b := by
    apply mul_right_cancel (b := r a b)
    rw [← sq,sqr,e,e,div_mul_div_cancel,div_self']
  refine ⟨sqr,fun g a b => ?_⟩
  by_cases ha : a = 1
  · rw [ha,map_one,left,left]
  by_cases hb : b = 1
  · rw [hb,map_one,right,right]
  by_cases p : a = b
  · rw [p,d,d]
  have orbit : ∀ (t : Three) (x y : Klein), x ≠ 1 → y ≠ 1 → x ≠ y →
      (rotate t x = x ∧ rotate t y = y) ∨ (rotate t x = y ∧ rotate t y = x*y) ∨
      (rotate t x = x*y ∧ rotate t y = x) := by decide +kernel
  rcases orbit g a b ha hb p with ⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
  · rw [s,t]
  · rw [s,t,h,d,mul_one,sym]
  · rw [s,t,l,d,one_mul,sym]

theorem symmetric_triality (j : Three → Klein → Klein → A)
    (c : ∀ g a b t, j g a b * j g (a*b) t = j g b t * j g a (b*t))
    (p : ∀ g h a b, j (g*h) b a / j (g*h) a b = (j h b a / j h a b) *
      (j g (rotate h b) (rotate h a) / j g (rotate h a) (rotate h b))) :
    ∀ g a b, j g a b = j g b a := by
  let r (g : Three) (a b : Klein) := j g b a / j g a b
  have h (g) := alternating (j g) (c g) (r g) (fun _ _ => rfl)
  intro g a b
  let χ : Three →* A := MonoidHom.mk' (fun t => r t b a) (by
    intro s t
    exact (p s t b a).trans (by rw [mul_comm]; exact congrArg (· * r t b a) ((h s).2 t b a)))
  apply div_eq_one.mp
  have cube : χ g ^ 3 = 1 := by
    rw [← map_pow,(show ∀ t : Three, t ^ 3 = 1 by decide +kernel) g,map_one]
  change χ g ^ (2+1) = 1 at cube
  rw [pow_succ,show χ g ^ 2 = 1 from (h g).1 b a,one_mul] at cube
  exact cube

end CatLib.RankFour.RepA4
