/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:00:56 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrection.Through41

/-! # The arithmetic correction for the quartic case of Lemma 9.4 -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside

/-- The complete bounded certificate removes the computational input
from the real conjugate estimate. -/
theorem correction_lt (t s h z : ℕ) (k : ℤ) (trace : t≤40) (norm : h=1 ∨ h=4)
    (zz : z ≤ t^2/4) (sz : z<s) (su : s≤3*t^2/8) (av : s≤(t^2+4*z)/4)
    (bn : 0 ≤ (z:ℤ)^2-4*h)
    (paired : ((t:ℤ)*z-2*k)^2=((t:ℤ)^2-4*s+4*z)*((z:ℤ)^2-4*h))
    (constraints : (Coefficients.mk t s k h).pairConstraints z)
    {a b c d : ℝ} (roots : (Coefficients.mk t s k h).roots a b c d)
    (positive : 0 ≤ a) (small : a ≤ 1) :
    weight b+weight c+weight d < 17/20 :=
  correction_lt_of_check checkedThrough41 t s h z k trace norm zz sz su av bn paired constraints roots positive small

end CatLib.RankFour.QuarticBounds.Outside
