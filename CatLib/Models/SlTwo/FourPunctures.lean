/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.BurauHomology

/-! # Four punctures via the folded Burau action
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.FourPunctures
open ArtinBraid ArtinBraid.Burau

/-- Birman's two additional relations on the four-strand braid group. -/
def sphereRelations : Set (GroupOn 4) :=
  let u := generator 4 0
  let v := generator 4 1
  let w := generator 4 2
  {u*v*w * (w*v*u), (u*v*w)^4}

/-- The mapping class group of the four-punctured sphere in Birman's
presentation, allowing permutations of the punctures. -/
abbrev MappingClass := GroupOn 4 ⧸ Subgroup.normalClosure sphereRelations

/-- Pass from braids to spherical mapping classes. -/
def ofBraid : GroupOn 4 →* MappingClass := QuotientGroup.mk' _

private theorem braid : generator 3 0 * generator 3 1 * generator 3 0 =
    generator 3 1 * generator 3 0 * generator 3 1 := adjacent_braid 3 0 (by decide)

/-- On the double cover the two outer exchanges act alike. -/
def fold : GroupOn 4 →* GroupOn 3 :=
  ArtinBraid.lift (n := 4) (fun i => if i = 1 then generator 3 0 else generator 3 1)
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all)
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact braid | exact braid.symm)

@[simp] theorem fold_generator (i : Fin 3) :
    fold (generator 4 i) = if i = 1 then generator 3 0 else generator 3 1 := by
  unfold fold
  rw [lift_generator]

/-- Hyperbolic action on torus homology detects pseudo-Anosov classes in
the four-puncture presentation. -/
def IsPseudoAnosov (φ : MappingClass) : Prop :=
  ∃ g, ofBraid g = φ ∧ 2 < |(homology (fold g)).val.trace|

variable {k : Type*} [Field k]

def triangle : GroupOn 3 := generator 3 1 * generator 3 0 * generator 3 1

theorem triangle_square (v : kˣ) :
    matrix v 3 triangle ^ 2 = (v : k)^6 • (1 : Matrix (Fin 2) (Fin 2) k) := by
  unfold triangle
  rw [map_mul,map_mul,matrix_three,matrix_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def onBraid (v : kˣ) :
    GroupOn 4 →* Module.End k (Module.End k (Fin 2 → k)) :=
  ((projective v 3).conjugation (projective v 3)).comp fold

/-- Conjugation on operators removes the scalar ambiguity of the lift. -/
def quantum (v : kˣ) :
    MappingClass →* Module.End k (Module.End k (Fin 2 → k)) :=
  QuotientGroup.lift (Subgroup.normalClosure sphereRelations)
    (onBraid v) (by
      apply Subgroup.normalClosure_le_normal
      have he : (projective v 3).conjugation (projective v 3) triangle ^ 2 = 1 :=
        (scalar_power_iff v triangle 2).mpr ⟨_,triangle_square v⟩
      intro g hg
      change (projective v 3).conjugation (projective v 3) (fold g) = 1
      simp only [sphereRelations,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      rcases hg with rfl|rfl
      · have eq : fold (generator 4 0 * generator 4 1 * generator 4 2 *
            (generator 4 2 * generator 4 1 * generator 4 0)) = triangle^2 := by
          simp [triangle,sq]
        rw [eq,map_pow,he]
      · have eq : fold ((generator 4 0 * generator 4 1 * generator 4 2)^4) = triangle^4 := by
          simp [triangle]
        rw [eq,map_pow,show 4 = 2 * 2 by decide,pow_mul,he,one_pow])

@[simp] theorem quantum_ofBraid (v : kˣ) (g : GroupOn 4) :
    quantum v (ofBraid g) =
      (projective v 3).conjugation (projective v 3) (fold g) := rfl


/-- The absolute integral trace is independent of the chosen braid lift. -/
theorem abs_trace_eq_of_eq {g h : GroupOn 4} (e : ofBraid g = ofBraid h) :
    |(homology (fold g)).val.trace| = |(homology (fold h)).val.trace| := by
  let v := Complex.unitI
  have he := congrArg (quantum v) (show ofBraid (g*h⁻¹) = 1 by simp [e])
  rw [quantum_ofBraid,map_one] at he
  obtain ⟨c,hc⟩ := (scalar_power_iff v (fold (g*h⁻¹)) 1).mp (by rw [pow_one]; exact he)
  rw [pow_one] at hc
  have ht : matrix v 3 (fold g) = c • matrix v 3 (fold h) := by
    have hx := congrArg (· * matrix v 3 (fold h)) hc
    rwa [← map_mul,← map_mul,inv_mul_cancel_right,Matrix.smul_mul,Matrix.one_mul] at hx
  obtain ⟨tg,dg⟩ := matrix_I_trace_det (fold g)
  obtain ⟨th,dh⟩ := matrix_I_trace_det (fold h)
  unfold v at ht
  rw [ht,Matrix.det_smul,dh,mul_one,Fintype.card_fin] at dg
  have hn : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one dg (by decide)
  rw [ht,Matrix.trace_smul,th,smul_eq_mul] at tg
  have hn' := congrArg norm tg.symm
  rw [norm_mul,hn,one_mul,Complex.norm_intCast,Complex.norm_intCast] at hn'
  exact_mod_cast hn'

theorem pseudoAnosov_iff (g : GroupOn 4) :
    IsPseudoAnosov (ofBraid g) ↔ 2 < |(homology (fold g)).val.trace| := by
  refine ⟨?_,fun h => ⟨g,rfl,h⟩⟩
  rintro ⟨h,he,ht⟩
  rwa [← abs_trace_eq_of_eq he]

/-- Andersen–Masbaum–Ueno in the presentation model of the sphere with
four punctures. The parameter v is the square of the bracket parameter. -/
theorem eventually_infinite_order {φ : MappingClass} (hφ : IsPseudoAnosov φ) :
    ∀ᶠ p : ℕ in Filter.atTop, ∀ v : ℂˣ, IsPrimitiveRoot (v:ℂ) p →
      ¬ IsOfFinOrder (quantum v φ) := by
  obtain ⟨g,rfl,hg⟩ := hφ
  exact eventually_infinite_order_of_hyperbolic _ hg

end CatLib.SlTwo.FourPunctures
