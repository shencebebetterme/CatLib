/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Braid/Homological/DehnTwistLift.
-/
module

public import CatLib.Topology.LogChange
public import CatLib.BraidGroup.LawrenceKrammer.Homology.Lift

@[expose] public section

/-!
# Logarithm changes along an isotopy

Let `J` be a continuous family of injective maps of the disc into the plane that starts at the
inclusion and ends at a member `k` of `CatLib.DiscBraid.discHomeoGroup P`.  The lift of `k` to the cover
`CatLib.DiscBraid.LKCover P` changes the two logarithms carried by a point of the cover by the changes of
the logarithms of the moved product and of the moved squared difference along the family,
measured against their changes above the base point (`CatLib.DiscBraid.LKCover.logs_of_family`).

-/

open Metric

namespace CatLib.DiscBraid

namespace LKCover

variable {P : Finset (Metric.ball (0 : ℂ) 1)}
  {J : unitInterval × Metric.closedBall (0 : ℂ) 1 → ℂ}

/-- **The lift along a family.**  Let `J` be a continuous family of injective maps of the disc
into the plane from the inclusion to a member `k` of `discHomeoGroup P`, and let `F` be a
continuous self-map of the cover that lies above the action of `k`, commutes with the covering
transformations and fixes the base point.  Then `F` adds to each of the two logarithms of a
point `x` of the cover the change of the logarithm of the corresponding moved function along
the family at the configuration of `x`, minus its change at the base configuration. -/
theorem logs_of_family (hJ : Continuous J) (hinj : ∀ s, Function.Injective fun z => J (s, z))
    (h0 : ∀ z : closedBall (0 : ℂ) 1, J (0, z) = z) (k : discHomeoGroup P)
    (h1 : ∀ z, J (1, z) = k.1 z) {F : LKCover P → LKCover P} (hF : Continuous F)
    (hproj : ∀ x, proj P (F x) = PairConfig.map P k (proj P x))
    (hdeck : ∀ a x, F (deck P a x) = deck P a (F x)) (hbase : F (base P) = base P)
    (x : LKCover P) :
    (F x).1.2.1 = x.1.2.1 + Complex.logChange (fun s => movedProd P J (s, proj P x)) -
        Complex.logChange (fun s => movedProd P J (s, PairConfig.base P)) ∧
      (F x).1.2.2 = x.1.2.2 + Complex.logChange (fun s => movedSep P J (s, proj P x)) -
        Complex.logChange (fun s => movedSep P J (s, PairConfig.base P)) := by
  obtain ⟨U, V, hU, hV, hUexp, hVexp, hU0, hV0, hUdeck, hVdeck⟩ := exists_logs_of_family hJ hinj h0
  have hLU : ∀ y : LKCover P, Complex.logChange (fun s => movedProd P J (s, proj P y)) =
      U (1, y) - y.1.2.1 := fun y => by
    rw [Complex.logChange_eq (ℓ := fun s => U (s, y))
      (hU.comp (continuous_id.prodMk continuous_const)) fun s => hUexp s y, hU0]
  have hLV : ∀ y : LKCover P, Complex.logChange (fun s => movedSep P J (s, proj P y)) =
      V (1, y) - y.1.2.2 := fun y => by
    rw [Complex.logChange_eq (ℓ := fun s => V (s, y))
      (hV.comp (continuous_id.prodMk continuous_const)) fun s => hVexp s y, hV0]
  have hUexp' : ∀ y, Complex.exp (U (1, y)) =
      PairConfig.punctureProd P (PairConfig.map P k (proj P y)) := fun y => by
    rw [hUexp, movedProd_eq_of_mem 1 k h1]
    rfl
  have hVexp' : ∀ y, Complex.exp (V (1, y)) =
      PairConfig.sepSq P (PairConfig.map P k (proj P y)) := fun y => by
    rw [hVexp, movedSep_eq_of_mem 1 k h1]
    rfl
  have hκa : Complex.exp (U (1, base P) - (base P).1.2.1) = 1 := by
    rw [Complex.exp_sub, hUexp', (base P).2.1]
    show PairConfig.punctureProd P (PairConfig.map P k (PairConfig.base P)) /
      PairConfig.punctureProd P (PairConfig.base P) = 1
    rw [PairConfig.map_base, div_self (PairConfig.punctureProd_ne_zero P _)]
  have hκb : Complex.exp (V (1, base P) - (base P).1.2.2) = 1 := by
    rw [Complex.exp_sub, hVexp', (base P).2.2]
    show PairConfig.sepSq P (PairConfig.map P k (PairConfig.base P)) /
      PairConfig.sepSq P (PairConfig.base P) = 1
    rw [PairConfig.map_base, div_self (PairConfig.sepSq_ne_zero P _)]
  let F' : LKCover P → LKCover P := fun y =>
    ⟨(PairConfig.map P k (proj P y), U (1, y) - (U (1, base P) - (base P).1.2.1),
      V (1, y) - (V (1, base P) - (base P).1.2.2)),
      by
        show Complex.exp (U (1, y) - (U (1, base P) - (base P).1.2.1)) = _
        rw [Complex.exp_sub, hκa, div_one, hUexp'],
      by
        show Complex.exp (V (1, y) - (V (1, base P) - (base P).1.2.2)) = _
        rw [Complex.exp_sub, hκb, div_one, hVexp']⟩
  have hF' : Continuous F' := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun y : LKCover P => ((1 : unitInterval), y) :=
      continuous_const.prodMk continuous_id
    exact (((PairConfig.map P k).continuous.comp (continuous_proj P)).prodMk
      (((hU.comp hc).sub continuous_const).prodMk ((hV.comp hc).sub continuous_const)))
  have hdeck' : ∀ a y, F' (deck P a y) = deck P a (F' y) := by
    intro a y
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show U (1, deck P a y) - (U (1, base P) - (base P).1.2.1) =
        U (1, y) - (U (1, base P) - (base P).1.2.1) +
          ((Multiplicative.toAdd a).1 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hUdeck]
      ring
    · show V (1, deck P a y) - (V (1, base P) - (base P).1.2.2) =
        V (1, y) - (V (1, base P) - (base P).1.2.2) +
          ((Multiplicative.toAdd a).2 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hVdeck]
      ring
  have hbase' : F' (base P) = base P := by
    apply Subtype.ext
    refine Prod.ext (PairConfig.map_base P k) (Prod.ext ?_ ?_)
    · show U (1, base P) - (U (1, base P) - (base P).1.2.1) = (base P).1.2.1
      ring
    · show V (1, base P) - (V (1, base P) - (base P).1.2.2) = (base P).1.2.2
      ring
  have hFF' : F = F' := eq_of_proj_eq P hF hF' (fun y => hproj y) hdeck hdeck'
    (hbase.trans hbase'.symm)
  have hb1 := hLU (base P)
  have hb2 := hLV (base P)
  have hx1 := hLU x
  have hx2 := hLV x
  rw [hFF']
  constructor
  · show U (1, x) - (U (1, base P) - (base P).1.2.1) = _
    have hb1' : Complex.logChange (fun s => movedProd P J (s, PairConfig.base P)) =
        U (1, base P) - (base P).1.2.1 := hb1
    rw [hx1, hb1']
    ring
  · show V (1, x) - (V (1, base P) - (base P).1.2.2) = _
    have hb2' : Complex.logChange (fun s => movedSep P J (s, PairConfig.base P)) =
        V (1, base P) - (base P).1.2.2 := hb2
    rw [hx2, hb2']
    ring

end LKCover

end CatLib.DiscBraid
