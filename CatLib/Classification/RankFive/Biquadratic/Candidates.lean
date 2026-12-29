/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:16:10 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Residues

/-!
# A finite check of the biquadratic inequalities

All comparisons round *outwards*. The integer square root gives
one-sided bounds at scale 32. The inner two loops are skipped when
the gap already fails with the greatest admissible remaining values.
The candidate check is evaluated by the kernel.
-/

@[expose] public section
namespace CatLib.RankFive.Biquadratic
set_option maxHeartbeats 2000000
set_option maxRecDepth 64000

def floor32 (u : ℕ) : ℕ := (1024*u).sqrt

/-- The residual squared Fourier magnitudes and trace. -/
def residual (g A u v w : ℕ) : Bool :=
  g == 4 &&
    ((A == 16 && u == 112 && v == 128 && w == 224) ||
     (A == 24 && u == 272 && v == 288 && w == 544) ||
     (A == 24 && u == 352 && v == 384 && w == 528))

def check (g k : ℕ) : Bool :=
  let A := 4 + g*k
  let M := 32000*((g-1)*k)
  let dom := QuarticTrace.residues g 1 A
  dom.all fun u =>
    let a := floor32 u + 1
    if M < 130*a + 578*32*A then
      dom.all fun v =>
        let b := floor32 v
        if u < v ∧ M+1156*b < 1286*a+578*32*A then
          dom.all fun w =>
            let c := floor32 w
            if v < w ∧ b+c < 32*A+a ∧ M+578*b < 708*a+578*(c+1) ∧
                (u*v*w).sqrt^2 = u*v*w then residual g A u v w
            else true
        else true
    else true

theorem computed :
    ((List.range 15).all fun i => check 4 (i+1)) = true ∧
    ((List.range 5).all fun i => check 5 (i+1)) = true ∧
    ((List.range 2).all fun i => check 6 (i+1)) = true := by
  decide +kernel

end CatLib.RankFive.Biquadratic
