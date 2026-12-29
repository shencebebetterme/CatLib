/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:15:18 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Normalize
public import CatLib.Classification.RankThree.EvenE6.Parameters
public import CatLib.Models.EvenE6.Recoupling
public import CatLib.FusionCategory.FusionMultiplicity.Specialization

/-! # Realization and exhaustiveness of the even E₆ solutions

Specialize the existing even E₆ model by a field automorphism. The
normal-form theorem identifies every rigid solution with one of these
models after changing trivalent bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6
open CategoryTheory FusionMultiplicity Coordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The self-dual form of the Hagge–Hong solution. -/
def form : rules.RigidForm ℂ where
  data := recoupling
  dual := id
  invol _ := rfl
  uniqueVac := vacuum_unique
  invertible i := isUnit_iff_ne_zero.mpr (vacuum_nonzero i)
  snake := vacuum_inverse

namespace Parameter

variable (a : Parameter)

/-- A Galois conjugate, with its vacuum pairing. -/
def model : rules.RigidForm ℂ := form.map a.automorphism.toRingEquiv.toRingHom

@[simp] theorem original_model : original.model = form := by
  rw [model,original_aut]
  rfl

/-- Every pair of models is related by one coefficient-field automorphism,
which carries the two parameters and the entire rigid form simultaneously. -/
theorem model_conjugate (c : Parameter) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ a.b = c.b ∧ σ a.z = c.z ∧
      a.model.map σ.toRingEquiv.toRingHom = c.model := by
  let σ := a.automorphism.symm.trans c.automorphism
  have e (x : ℂ) : σ (a.automorphism x) = c.automorphism x := by simp [σ]
  refine ⟨σ,?_,?_,?_⟩
  · rw [← a.map_I,e,c.map_I]
  · rw [← a.map_sqrt,e,c.map_sqrt]
  · unfold model
    rw [Rules.RigidForm.map_comp]
    exact congrArg form.map (RingHom.ext e)

abbrev Space := a.model.Space

instance : RigidCategory a.Space := a.model.rigid
instance : FusionCategory ℂ a.Space := a.model.fusion

private theorem one : a.automorphism (Coeff.value eight / 8) = 1 := by
  norm_num [Coeff.value,eight]

private theorem zero : a.automorphism (Coeff.value 0 / 8) = 0 := by simp

private theorem neg : a.automorphism (Coeff.value (-eight) / 8) = -1 := by
  norm_num [Coeff.value,eight]

theorem normalized : (coordinates a.model.data).Normal := by
  refine ⟨⟨⟨a.one,a.one,a.one⟩,?_,?_⟩,a.one⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · exact a.one
    · exact a.zero
    · exact a.zero
    · exact a.neg
  · ext i j
    fin_cases i <;> fin_cases j
    · exact a.zero
    · exact a.one
    · exact a.one
    · exact a.zero

theorem B_entry : (coordinates a.model.data).B 1 0 = a.b := by
  change a.automorphism (Coeff.value eightI / 8) = _
  norm_num [Coeff.value,eightI]

theorem vacuum : (coordinates a.model.data).M 0 0 = (a.z-1)/2 := by
  change a.automorphism (Coeff.value (-4,4,0,0) / 8) = _
  norm_num [Coeff.value,map_ofNat]
  ring

theorem coordinates_eq : coordinates a.model.data = canonical a.b ((a.z-1)/2) := by
  rw [(normal_form _ a.normalized).2.2,a.B_entry,a.vacuum]

end Parameter

theorem of_normal (R : Solution) [RigidCategory R.Space] (h : (coordinates R).Normal) :
    ∃ a : Parameter, R = a.model.data := by
  obtain ⟨i,j,e⟩ := normal_form R h
  let a : Parameter := ⟨_,_,i,j⟩
  refine ⟨a,coordinates_injective ?_⟩
  have t : (a.z-1)/2 = (coordinates R).M 0 0 := by dsimp [a]; ring
  rw [a.coordinates_eq,t]
  exact e

/-- Every rigid recoupling with these multiplication rules lies in a
vertex-gauge orbit of a Galois conjugate. -/
theorem orbit (R : Solution) [RigidCategory R.Space] :
    ∃ (u : Gauge) (a : Parameter), u • R = a.model.data := by
  obtain ⟨u,h⟩ := exists_normal R
  obtain ⟨r⟩ := TensorCategory.nonempty_rigidCategory_of_equivalence
    (Rules.VertexGauge.equivalence u R) ⟨inferInstance⟩
  exact ⟨u,of_normal _ h⟩

end CatLib.EvenE6
