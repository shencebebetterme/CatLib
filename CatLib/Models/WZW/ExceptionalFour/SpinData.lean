/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:10:09 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Coordinates

/-! # Diagonal coefficients and a two-dimensional spin representation -/

@[expose] public section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Coef

/-- Diagonal of the projection onto the seven-dimensional channel. -/
def p : Target → Path → Coef
  | 2 => ![real (-7) (-6) 5 3 2,real 15 9 (-7) (-4) 12,real 1 1 (-1) 0 4,real 18 12 (-10) (-7) 6,0,0]
  | 3 => ![real (-54) (-39) 32 23 6,real 8 5 (-4) (-3) 3,0,real 42 27 (-22) (-17) 6,real 1 1 (-1) 0 3,0]
  | 5 => ![real 0 (-3) 2 1 6,0,0,real 6 3 (-2) (-1) 6,0,0]
  | 6 => ![real (-7) (-5) 4 3 3,real 8 5 (-4) (-3) 12,real 6 3 (-2) (-1) 12,real 18 3 (-2) (-7) 6,real (-2) 1 (-1) 1 3,real (-1) 1 (-1) 1 6]
  | 7 => ![0,real 2 (-1) 0 1 12,0,real 6 (-3) 2 (-2) 6,real (-1) 2 (-1) 1 6,real 0 3 (-2) 1 12]
  | 8 => ![0,0,0,real 6 (-3) 2 (-1) 6,real 0 3 (-2) 1 6,0]
  | _ => fun _ => 0

def r : Path → Coef := ![real (-1) 2 1 (-1) 2,real 0 1 0 (-1) 2,real 2 (-3) (-2) 1 2,real 1 0 0 0,real 3 (-2) (-1) 1 2,real (-2) 1 1 (-1)]
def w (i : Path) := mdim (pathTarget i) * (mdim 6 * mdim 1).recipro
def sx : Path → Coef := ![real (-1) 1 (-1) 0 2,real 2 (-1) 0 (-1) 2,real (-2) 1 0 1 2,real 1 0 0 0,real (-1) (-1) 1 0 2,real 2 1 0 (-1) 2]
def sy : Path → Coef := ![real 1 1 1 0 2,real 1 0 0 0,real 1 0 0 0,real 0 0 0 0,real (-1) 0 (-1) (-1) 2,real (-1) (-1) 0 0]
def sd : Coef := real (-2) 1 (-1) 1

def spin (i : Path) (a b : Fin 2) : Coef :=
  if a = 0 then (if b = 0 then sx i else sy i)
  else (if b = 0 then sd * sy i else -sx i)

noncomputable def S (i : Path) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => (spin i a b).val

theorem square (i : Path) : S i * S i = 1 := by
  have h : ∀ (j : Path) (a b : Fin 2), (total (fun k => spin j a k * spin j k b) -
      (if a = b then 1 else 0)).vanishes = true := by decide +kernel
  ext a b
  simpa [S, Matrix.mul_apply, Matrix.one_apply, apply_ite val] using eq (h i a b)

def factor (i j k : Path) (a b : Fin 2) : Coef :=
  total (fun l => spin i a l * spin k l b) + total (fun l => spin k a l * spin j l b)

theorem factor_val (i j k : Path) (a b : Fin 2) :
    (factor i j k a b).val = (S i * S k) a b + (S k * S j) a b := by
  simp [S, factor, Matrix.mul_apply]

end Coef
end CatLib.WZW.ExceptionalFour
