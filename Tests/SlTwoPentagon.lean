/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:13:40 +08:00
-/
import CatLib.Models.SlTwo.RacahPentagon

/-! # The Biedenharn–Elliott identity as a standalone client

No auxiliary matrix data or coherence hypotheses enter these statements.
-/

open CatLib.SlTwo

example (k : ℕ) (a b c d e x p z t : Weight k) :
    ∑ y, racahF k a b c p x y * racahF k a y d e p t * racahF k b c d t y z =
      racahF k x c d e p z * racahF k a b z e x t :=
  racahF_pentagon k a b c d e x p z t

example (k : ℕ) (a b c d i j : Weight k) :
    ∑ l, racahF k a b c d i l * crossing k a l d * racahF k b c a d l j =
      crossing k a b i * racahF k b a c d i j * crossing k a c j :=
  racahF_hexagon k a b c d i j

#print axioms Racah.series_recurrence
#print axioms Racah.neighbor_product
#print axioms Racah.center_product
#print axioms racahF_generatorPentagon
#print axioms racahF_pentagon
#print axioms racahF_hexagon
#print axioms racahF_rows
#print axioms racahF_columns
