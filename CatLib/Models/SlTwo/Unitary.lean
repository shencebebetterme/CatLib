/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:25:19 +08:00
-/
module

public import CatLib.Models.SlTwo.Category
public import CatLib.Models.GradedHilbert.UnitaryModular

/-! # A unitary modular realization of real sl₂ recoupling data

For a self-dual simple object the raw cup may be `-d` times the adjoint of
the cap. Its squared length is still `d²`. Allowing either sign in this
normalization includes the odd weights of `SU(2)ₖ`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.FusionChannels
namespace CatLib.GradedHilbert.Recoupled
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I] {N : FusionChannels I} (A : N.Recoupling ℂ)
    [BraidedCategory A.Space] [RigidCategory A.Space]

/-- A vacuum entry `F[0,0] = ±1/d` gives standard solutions on the Hilbert lines.
The sign disappears from the squared norm of the cup, and the positive ribbon
trace fixes the common value of the two normalized closures. -/
theorem standardSolutions_of_signed_lines (r : RibbonStructure A.Space)
    (realF : ∀ a b c d x y, star (A.F a b c d x y) = A.F a b c d x y)
    (dim : I → ℝ) (positive : ∀ a, 0 < dim a)
    (selfDual : ∀ a, N.allows a a N.unit)
    (vacuum : ∀ a, ((dim a : ℂ) * A.F a a a a N.unit N.unit) ^ 2 = 1)
    (traceLine : ∀ a, (r.trace (𝟙 (show A.Space from GradedVec.line ℂ a))).asHom =
      (dim a : ℂ) • 𝟙 (𝟙_ A.Space)) :
    letI U : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
    letI : RigidCategory (Recoupled A) := U.rigid
    (ribbon A r).HasStandardSolutions := by
  let U : UFC (Recoupled A) := (ofRealRecoupling A realF).unitaryFusionCategory
  let : RigidCategory (Recoupled A) := U.rigid
  intro i
  let _ := simple_obj (forget A) i.rep
  obtain ⟨a, ⟨e⟩⟩ := GradedVec.line_iso_simple ℂ ((forget A).obj i.rep)
  let L : Recoupled A := line a
  refine ⟨L, L, ⟨(forget A).preimageIso (show (forget A).obj L ≅ (forget A).obj i.rep from e)⟩, ?_⟩
  let : Simple L := (simple_obj_iff (forget A) L).mp (GradedVec.simple_line ℂ a)
  have hF : A.F a a a a N.unit N.unit ≠ 0 := by
    intro h
    simpa [h] using vacuum a
  let p := linePairing A a (selfDual a) hF
  have hc : DualitySolution.cupClosure p (𝟙 L) = ((dim a ^ 2 : ℝ) : ℂ) • 𝟙 (𝟙_ (Recoupled A)) := by
    rcases sq_eq_one_iff.mp (vacuum a) with h | h
    · exact cupClosure_linePairing A a _ hF (dim a) (eq_inv_of_mul_eq_one_left h).symm
    · have hn : ((-dim a : ℝ) : ℂ) * A.F a a a a N.unit N.unit = 1 := by
        rw [Complex.ofReal_neg, neg_mul, h, neg_neg]
      simpa only [neg_sq] using
        cupClosure_linePairing A a (selfDual a) hF (-dim a) (eq_inv_of_mul_eq_one_left hn).symm
  have he : DualitySolution.capClosure p (𝟙 L) = ((1 : ℝ) : ℂ) • 𝟙 (𝟙_ (Recoupled A)) := by
    simpa only [Complex.ofReal_one, one_smul] using capClosure_linePairing A a (selfDual a) hF
  obtain ⟨hs, cup, _⟩ := DualitySolution.standard_rescale_of_closures p (dim a ^ 2) 1 (dim a)
    (sq_pos_of_pos (positive a)) (positive a) (mul_one _) hc he
  refine ⟨_, hs, DualitySolution.closures_eq_ribbonTrace _ (ribbon A r) hs (cup.trans ?_)⟩
  apply (forget A).map_injective
  rw [forget_trace]
  exact (traceLine a).symm

end CatLib.GradedHilbert.Recoupled

namespace CatLib.SlTwo.RecouplingData
open GradedHilbert
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ} (D : RecouplingData k)

/-- The recoupled graded spaces equipped with orthonormal bases in each weight. -/
abbrev HilbertCategory := Recoupled D.recoupling

/-- In a real recoupling gauge the Casimir phases give a unitary modular category.
The associator is orthogonal and both the twist and braiding act by unit phases. -/
@[instance_reducible] def unitaryModular
    (realF : ∀ a b c d x y, star (D.F a b c d x y) = D.F a b c d x y) :
    UMTC D.HilbertCategory :=
  Recoupled.unitaryModular D.recoupling D.ribbon D.modular realF
    (crossing k) (twistUnit k) (channels_symmetric k) (crossing_ne_zero k) D.braiding_hom
    (fun _ ↦ rfl)
    (fun a b c h ↦ (Complex.inv_eq_conj (norm_crossing k a b c h)).symm)
    (fun a ↦ (Complex.inv_eq_conj (norm_twist k a)).symm)
    (Recoupled.positive_trace_of_lines D.recoupling D.ribbon (fun a ↦ qdim k a)
      (fun a ↦ ⟨_, qdim_pos k a, rfl⟩) D.trace_line)
    (Recoupled.standardSolutions_of_signed_lines D.recoupling D.ribbon realF (qdim k) (qdim_pos k)
      (fun a ↦ (allows_vacuum k a a).mpr rfl) (fun a ↦ by
        change ((qdim k a : ℂ) * D.F a a a a 0 0) ^ 2 = 1
        rw [D.vacuum, pow_right_comm, neg_one_sq, one_pow]) D.trace_line)

/-- Forgetting the chosen bases gives an equivalence to the original graded category. -/
def hilbertEquivalence : D.HilbertCategory ≌ D.Category :=
  (Recoupled.forget D.recoupling).asEquivalence

instance : D.hilbertEquivalence.functor.Monoidal :=
  inferInstanceAs (Recoupled.forget D.recoupling).Monoidal

end CatLib.SlTwo.RecouplingData
