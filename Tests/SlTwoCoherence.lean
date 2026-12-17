/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:06:10 +08:00
-/
import CatLib.Models.SlTwo.RacahCategory
import CatLib.Models.SlTwo.RacahBalance
import CatLib.Models.SlTwo.RacahOrientation

/-! # Clients of the local sl₂ coherence identities

The fundamental hexagon itself has no pentagon hypothesis. The examples
below also check the separate implication from the two-term pentagon
to the full coefficient system and its categorical structures.
-/

noncomputable section
open CatLib CatLib.SlTwo CategoryTheory

variable {k : ℕ}

example (hk : 1 ≤ k) (a b d i j : Weight k) :
    let u : Weight k := ⟨1, by omega⟩
    ∑ l, racahF k a b u d i l * crossing k a l d * racahF k b u a d l j =
      crossing k a b i * racahF k b a u d i j * crossing k a u j :=
  racahF_hexagon_one hk a b d i j

example (a b c d x y : Weight k) :
    racahF k a b c d x y = racahF k a d c b y x :=
  racahF_swap_output k a b c d x y

example (a b c e x p z t : Weight k) (hab : (channels k).allows a b x)
    (hbz : (channels k).allows b z t) (hat : (channels k).allows a t e) :
    let w := Racah.frame k a b c e x p z t
    w.U k * w.down.sum k + w.V k * w.up.sum k = w.M k * qdim k t * w.sum k :=
  Racah.frame_recurrence_of_faces a b c e x p z t hab hbz hat

example : ModularTensorCategory ℂ LevelZero.data.Category := inferInstance

section
variable (gen : ∀ hk : 1 ≤ k, GeneratorPentagon hk (racahF k))

include gen in
example : RacahPentagon k := (racahPentagon_iff_generator k).mpr gen

example : (racahDataOfGenerator k gen).F = racahF k := rfl
example : ModularTensorCategory ℂ (racahDataOfGenerator k gen).Category := inferInstance
example : UMTC (racahDataOfGenerator k gen).HilbertCategory := racahUnitaryOfGenerator k gen
example :
    let D := racahDataOfGenerator k gen
    (D.ribbon.sMatrix ℂ).submatrix D.labels D.labels = complexS k :=
  (racahDataOfGenerator k gen).sMatrix_eq
end

#print axioms racahF_hexagon_one
#print axioms crossing_hexagon_of_generator
#print axioms Racah.frame_recurrence_of_faces
#print axioms Racah.neighbor_orientation
#print axioms racahPentagon_iff_generator
#print axioms racahUnitaryOfGenerator
