/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Presentation

/-! # Elementary square and digon coefficients

Each orbit of a left and a right generator carries one nonzero scalar.
The matrix convention here uses inclusions, with the moving step first.
The projection convention transposes the inverse matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path.Gauge
open CategoryTheory MonoidalCategory Actions
open scoped Classical goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

abbrev Weights := Color → Color → Label → ℂˣ

def low (f : Label → Label) (x : Label) : Label :=
  if rank24.height (f x) < rank24.height x then f x else x

/-- The shortest vertex of the joint orbit. -/
def base (c r : Color) (x : Label) : Label :=
  low (rank24.mate r) (low (Exchange.left c) x)

/-- Exponent of the orbit parameter for an inclusion entry.
The exponent of a projection entry has the opposite sign. -/
def exponent (c r : Color) (x x' y y' : Label) : ℤ :=
  let b := base c r x
  if Exchange.left c x ≠ rank24.mate r x then
    if x = y ∨ x = x' then 0
    else if rank24.height x = rank24.height b + 1 then -1 else 1
  else if x = b then (if y' = b then 2 else 1)
  else if y' = b then 1
  else (if x = y then 0 else -1) + (if x = x' then 0 else -1)

/-- The elementary coefficient before the orbit parameter is inserted. -/
def fixed (inv : Bool) (c r : Color) (x x' y y' : Label) : Z :=
  let before := (fwd (some c) x).filter fun z => decide (rgt r z y')
  let row := (fwd (some c) x).head? == some y
  let col := (fwd (some c) x').head? == some y'
  if before.length = 2 then (if inv then U col row else U row col) else Z.one

def coeff (q : Weights) (inv : Bool) (c r : Color) (x x' y y' : Label) : ℂ :=
  let n := exponent c r x x' y y'
  val (fixed inv c r x x' y y') *
    ↑(q c r (base c r x) ^ (if inv then -n else n))

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)

local notation "V" => atLabel e


/-- The left translates of the simple objects by one generator. -/
structure LeftEdges where
  into : ∀ c x y, V y ⟶ (e (generator c)).rep ⊗ V x
  out : ∀ c x y, (e (generator c)).rep ⊗ V x ⟶ V y
  split : ∀ c x y, y ∈ fwd (some c) x → into c x y ≫ out c x y = 𝟙 _

/-- Scalar interchange equations on an arbitrary joint orbit. -/
structure Local where
  R : RightEdges e
  L : LeftEdges e
  q : Weights
  front : ∀ c r x x' y y', rgt r x x' → y' ∈ fwd (some c) x' →
      y ∈ fwd (some c) x → rgt r y y' →
    L.into c x' y' ≫ (e (generator c)).rep ◁ R.into r x x' ≫ (α_ ((e (generator c)).rep) (V x) ((e (generator r)).rep)).inv ≫
      L.out c x y ▷ (e (generator r)).rep ≫ R.out r y y' = coeff q false c r x x' y y' • 𝟙 (V y')
  back : ∀ c r x x' y y', rgt r x x' → y' ∈ fwd (some c) x' →
      y ∈ fwd (some c) x → rgt r y y' →
    R.into r y y' ≫ L.into c x y ▷ (e (generator r)).rep ≫ (α_ ((e (generator c)).rep) (V x) ((e (generator r)).rep)).hom ≫
      (e (generator c)).rep ◁ R.out r x x' ≫ L.out c x' y' = coeff q true c r x x' y y' • 𝟙 (V y')

end CatLib.MoritaClassification.RankTen.Path.Gauge
