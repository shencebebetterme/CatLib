/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:56:28 +08:00
-/
module

public import CatLib.AlgebraicGeometry.EquationIdeal
public import CatLib.FusionCategory.Deformation.TensoratorGauge

/-! # Polynomial gauge test on two-cochains

For fixed comparisons, a change of basis is detected by two inverse
equations and the quadratic equation intertwining the comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory PolyMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C D : Type*} [Category* C] [Category* D] (k : Type*) [Field k]
    [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
    {F : C ⥤ D} (s t : TwoCochain F)

/-- The comparison at the output agrees with the two comparisons at
the inputs. Include the inverse as an independent unknown. -/
def gaugeDefect (p : End F × End F) :=
  (p.1 * p.2 - 1, p.2 * p.1 - 1, gaugeOutput F k p.1 s - gaugeInputs F k t p.1 p.1)

theorem compatible_iff_zero :
    (∃ i : F ≅ F, Compatible s t i) ↔ ∃ p, gaugeDefect k s t p = 0 := by
  constructor
  · rintro ⟨i,h⟩
    let g := (Aut.unitsEndEquivAut F).symm (.of i)
    refine ⟨(g.val,g.inv),Prod.ext (sub_eq_zero.mpr g.val_inv)
      (Prod.ext (sub_eq_zero.mpr g.inv_val) (sub_eq_zero.mpr ?_))⟩
    ext X Y
    exact h X Y
  · rintro ⟨⟨a,b⟩,eq⟩
    have l : a * b = 1 := sub_eq_zero.mp (congrArg Prod.fst eq)
    have r : b * a = 1 := sub_eq_zero.mp (congrArg Prod.fst (congrArg Prod.snd eq))
    have h : gaugeOutput F k a s = gaugeInputs F k t a a :=
      sub_eq_zero.mp (congrArg Prod.snd (congrArg Prod.snd eq))
    let g : (End F)ˣ := ⟨a,b,l,r⟩
    exact ⟨(Aut.unitsEndEquivAut F g).asIso,
      fun X Y => NatTrans.congr_app (NatTrans.congr_app h X) Y⟩

variable [Module.Finite k (End F)]

theorem gaugeDefect_poly : IsPolyMap k (gaugeDefect k s t) := by
  have x : IsPolyMap k (fun p : End F × End F => p.1) := isPolyMap_fst
  have y : IsPolyMap k (fun p : End F × End F => p.2) := isPolyMap_snd
  exact ((IsPolyMap.bilin (LinearMap.mul k _) x y).sub (isPolyMap_const 1)).prodMk
    (((IsPolyMap.bilin (LinearMap.mul k _) y x).sub (isPolyMap_const 1)).prodMk
      ((IsPolyMap.bilin (gaugeOutput F k) x (isPolyMap_const s)).sub
        (IsPolyMap.bilin (gaugeInputs F k t) x x)))

/-- Ideal testing equality of two gauge classes, without finding a gauge. -/
def gaugeIdeal := Affine.equationIdeal (gaugeDefect_poly k s t)

theorem compatible_iff_proper [IsAlgClosed k] :
    (∃ i : F ≅ F, Compatible s t i) ↔ gaugeIdeal k s t ≠ ⊤ :=
  (compatible_iff_zero k s t).trans (Affine.EquationIdeal.proper_iff (gaugeDefect_poly k s t)).symm

theorem TensoratorSpace.gauge_iff_proper [IsAlgClosed k] (x y : TensoratorSpace F) :
    (gaugeSetoid F).r x y ↔ gaugeIdeal k x.val y.val ≠ ⊤ :=
  compatible_iff_proper k _ _

end CatLib.DavydovYetter
