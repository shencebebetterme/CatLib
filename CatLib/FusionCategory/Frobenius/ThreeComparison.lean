/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:56:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeReflection
public import CatLib.FusionCategory.Frobenius.RepeatedColor
public import CatLib.FusionCategory.Frobenius.AffineTriangle

/-! # The three generators for three distinct colors

Add a fourth stationary point and rotate it to the end. This sends
the two pair twists to the two standard triangle generators and kills
the full twist. Every peripheral element maps to torsion.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Three
open ArtinBraid ColoredBraid Disk Disk.Intervals Sphere BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {I : Type*} (w : Fin 3 → I)

def total : stabilizer w := ⟨fullTwist 3,pure_le_stabilizer w (full_pure 3)⟩

theorem pure_of_injective (inj : Function.Injective w) (g : stabilizer w) :
    g.val ∈ (endpointPerm 3).ker :=
  Equiv.ext fun i => inj (congrFun g.property i)

theorem generate (inj : Function.Injective w) (K : Subgroup (stabilizer w))
    (hx : adjacentTwist w 1 ∈ K) (hy : adjacentTwist w 0 ∈ K) (hz : total w ∈ K) :
    ⊤ ≤ K := by
  have le : (endpointPerm 3).ker ≤ K.map (stabilizer w).subtype := by
    rw [pure_intervals]
    apply (Subgroup.closure_le _).mpr
    rintro _ (h|⟨i,l,_,hi,rfl⟩)
    · exact h.elim
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl|rfl|rfl|rfl
    · exact Subgroup.one_mem _
    · rw [twist_one]; exact Subgroup.one_mem _
    · rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
      · exact ⟨_,hy,rfl⟩
      exact ⟨_,hx,rfl⟩
    rw [show i = 0 by omega,full_interval]
    exact ⟨_,hz,rfl⟩
  intro g _
  obtain ⟨k,hk,e⟩ := le (pure_of_injective w inj g)
  exact (show k = g from Subtype.ext e) ▸ hk

private def place : GroupOn 3 →* GroupOn 4 :=
  (MulAut.conj (rotation 4)⁻¹).toMonoidHom.comp (addStrand 3)

private theorem place_generator (i : Fin (3-1)) :
    place (generator 3 i) = generator 4 ⟨i.val,by omega⟩ := by
  let t := rotation 4
  change t⁻¹ * addStrand 3 (generator 3 i) * t⁻¹⁻¹ = _
  rw [addStrand_generator,inv_inv]
  have eq : t * generator 4 ⟨i.val,by omega⟩ =
      generator 4 (shift 3 i) * t := by
    simpa only [pow_one,shift,t] using rotation_power (n := 4) ⟨i.val,by omega⟩ 1 (by simp only; omega)
  rw [mul_assoc,← eq,inv_mul_cancel_left]

theorem comparison (inj : Function.Injective w) (r : ℕ) :
    ∃ q : stabilizer w →* Ordered r 4,
      q (adjacentTwist w 1) = Four.zero r ∧ q (adjacentTwist w 0) = Four.one r ∧
      q (total w) = 1 ∧ ∀ g ∈ twists (stabilizer w), q g ^ r = 1 := by
  let F := place.comp (stabilizer w).subtype
  have mem (g : stabilizer w) : F g ∈ (endpointPerm 4).ker :=
    (inferInstance : (endpointPerm 4).ker.Normal).conj_mem _ (pure_add (pure_of_injective w inj g)) _
  let q := (projection r (endpointPerm 4).ker).comp (F.codRestrict _ mem)
  have pair (i : Fin 2) : q (adjacentTwist w i) = Four.pair r ⟨i.val,by omega⟩ := by
    apply congrArg (projection r (endpointPerm 4).ker)
    apply Subtype.ext
    change place (twist (strand 3) i.val 2) = (generator 4 _)^2
    rw [twist_two,strand,dite_eq_left (by omega),map_pow,place_generator]
  refine ⟨q,pair 1,pair 0,?_,?_⟩
  · apply (QuotientGroup.eq_one_iff _).mpr
    exact kill_outer r _ _ ((OuterTwist.complement 3).conjugate (rotation 4)⁻¹)
  intro g hg
  exact projection_period r (endpointPerm 4).ker ((F.codRestrict _ mem) g)
    ((show DiskTwist g.val from hg).add.conjugate (rotation 4)⁻¹)

end CatLib.Frobenius.External.Three
