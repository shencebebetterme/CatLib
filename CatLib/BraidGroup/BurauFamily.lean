/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:46:32 +08:00
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import CatLib.BraidGroup.Burau
public import CatLib.CategoryTheory.Monoidal.Braid.Juxtaposition
public import CatLib.RepresentationTheory.Projective.InvariantBlock
public import CatLib.LinearAlgebra.ProjectiveSpecialization

/-! # Continuous Galois-equivariant families of Burau matrices
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
open Matrix

variable {n : ℕ}

/-- Multiplicative predicates on braids can be checked on crossings and inverse crossings. -/
theorem induction_generators {P : GroupOn n → Prop}
    (ho : P 1) (hm : ∀ x y, P x → P y → P (x*y))
    (hg : ∀ i, P (generator n i)) (hi : ∀ i, P (generator n i)⁻¹)
    (g : GroupOn n) : P g := by
  refine (ArtinBraid.induction (P := fun x => P x ∧ P x⁻¹) g ⟨ho,by simpa⟩
    (fun i => ⟨hg i,hi i⟩) ?_ ?_).1
  · exact fun a b ha hb => ⟨hm a b ha.1 hb.1,by rw [_root_.mul_inv_rev]; exact hm _ _ hb.2 ha.2⟩
  · exact fun a ha => ⟨ha.2,by rw [inv_inv]; exact ha.1⟩

namespace Burau
variable {k : Type*} [Field k]

/-- Matrix model of the same action, useful for specialization. -/
def matrix (v : kˣ) (n : ℕ) : GroupOn n →* Matrix (Fin (n-1)) (Fin (n-1)) k :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (action v n))

theorem matrix_apply (v : kˣ) (g : GroupOn n) :
    matrix v n g = LinearMap.toMatrixAlgEquiv' (R := k) ((projective v n).ρ g) := rfl

theorem matrix_det_ne (v : kˣ) (g : GroupOn n) : (matrix v n g).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp ((Group.isUnit g).map (matrix v n))).ne_zero

theorem scalar_power_iff (v : kˣ) (g : GroupOn n) (d : ℕ) :
    (projective v n).conjugation (projective v n) g ^ d = 1 ↔
      ∃ c : k, (matrix v n g) ^ d = c • 1 := by
  rw [ProjectiveRep.conjugation_pow_eq_one_iff]
  refine exists_congr fun c => ?_
  let f := (action v n g).toLinearMap
  let e := LinearMap.toMatrixAlgEquiv' (n := Fin (n-1)) (R := k)
  change f ^ d = c • 1 ↔ e f ^ d = c • 1
  rw [← e.injective.eq_iff,map_pow,map_smul,map_one]

theorem matrix_generator (v : kˣ) (i j l : Fin (n-1)) :
    matrix v n (generator n i) j l = (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * changeVector v i j := by
  change (projective v n).ρ (generator n i) (Pi.single l 1) j = _
  rw [projective_generator,step_apply]
  simp [Pi.single_apply]

theorem matrix_generator_inv (v : kˣ) (i : Fin (n-1)) :
    matrix v n (generator n i)⁻¹ = matrix v⁻¹ n (generator n i) := by
  unfold matrix
  simp only [MonoidHom.comp_apply,map_inv,action_generator]
  rfl


/-- Every braid matrix varies continuously with the parameter. -/
theorem continuous_matrix (g : GroupOn n) : Continuous (fun v : ℂˣ => matrix v n g) := by
  have gen (i : Fin (n-1)) : Continuous (fun v : ℂˣ => matrix v n (generator n i)) := by
    refine _root_.continuous_matrix fun j l => ?_
    simp only [matrix_generator,changeVector]
    split_ifs <;> fun_prop
  refine induction_generators (P := fun t => Continuous (fun v : ℂˣ => matrix v n t))
    ?_ ?_ gen ?_ g
  · simp only [map_one]; exact continuous_const
  · intro a b ha hb
    simp only [map_mul]
    exact ha.matrix_mul hb
  · intro i
    simp_rw [matrix_generator_inv]
    exact (gen i).comp continuous_inv

/-- Conjugating the entries amounts to conjugating the parameter. -/
theorem matrix_aut (g : GroupOn n) (v w : ℂˣ) (σ : ℂ ≃ₐ[ℚ] ℂ) (he : σ v = w) :
    matrix w n g = (matrix v n g).map σ := by
  have gen (a b : ℂˣ) (e : σ a = b) (i : Fin (n-1)) :
      matrix b n (generator n i) = (matrix a n (generator n i)).map σ := by
    ext u l
    simp only [Matrix.map_apply,matrix_generator,changeVector]
    split_ifs <;> simp [e]
  refine induction_generators (P := fun t => matrix w n t = (matrix v n t).map σ)
    ?_ ?_ (gen v w he) ?_ g
  · simp
  · intro a b ha hb
    rw [map_mul,map_mul,ha,hb]
    exact (σ.toRingEquiv.toRingHom.mapMatrix.map_mul _ _).symm
  · intro i
    rw [matrix_generator_inv,matrix_generator_inv]
    exact gen _ _ (by simp [he]) _

/-- A strict trace obstruction at i persists at all primitive parameters
of sufficiently large order. -/
theorem eventually_infinite_order (g : GroupOn n)
    (h : (Fintype.card (Fin (n-1)) : ℝ) ^ Fintype.card (Fin (n-1)) *
      ‖(matrix Complex.unitI n g).det‖ <
      ‖(matrix Complex.unitI n g).trace‖ ^ Fintype.card (Fin (n-1))) :
    ∀ᶠ p : ℕ in Filter.atTop, ∀ v : ℂˣ, IsPrimitiveRoot (v:ℂ) p →
      ¬IsOfFinOrder ((projective v n).conjugation (projective v n) g) := by
  filter_upwards [Matrix.eventually_pow_ne_scalar _ (continuous_matrix g)
    (fun x => matrix_det_ne x g) (matrix_aut g) h] with p hp
  intro v hv ho
  obtain ⟨m,hm,he⟩ := ho.exists_pow_eq_one
  obtain ⟨c,hc⟩ := (scalar_power_iff v g m).mp he
  exact hp v hv m hm c hc

end Burau

end CatLib.ArtinBraid
