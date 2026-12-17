/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:01:57 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGWeights
public import CatLib.Modular.WZW.ProbeRotation

/-! # The seven-dimensional G₂ representation

The signed letters together with a single zero letter parametrize the
weight basis. This gives the character at every evaluation point without
assuming the Weyl character formula or tensor closure.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType Finset AlternatingFourier QuantumGroup.Lusztig CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => G₂
local notation "J" => Bool × Fin 3
local notation "A" => vector hk
local notation "X" => Weight.alcoveModule (A)

private theorem dimension_bound : Module.finrank ℂ (X).obj.V ≤ 7 := by
  obtain ⟨Y,i,p,hi,hp⟩ := seven_subquotient hk
  let F := WeightModule.forget (G₂.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (G₂.restricted k)
  have inj : Function.Injective i.val.hom.hom :=
    (ModuleCat.mono_iff_injective (F.map i)).mp inferInstance
  have sur : Function.Surjective p.val.hom.hom :=
    (ModuleCat.epi_iff_surjective (F.map p)).mp inferInstance
  refine (LinearMap.finrank_le_finrank_of_surjective sur).trans
    ((LinearMap.finrank_le_finrank_of_injective inj).trans ?_)
  change Module.finrank ℂ (Fin 7 → ℂ) ≤ 7
  simp

def vectorLetter : Option (J) → Fin 2 → ℤ
  | none => 0
  | some j => step j

theorem vectorLetter_injective : Function.Injective vectorLetter := by
  rintro (_|i) (_|j) he
  · rfl
  · exact (step_ne_zero j he.symm).elim
  · exact (step_ne_zero i he).elim
  exact congrArg some (step_injective he)

theorem letter_mem (j : Option (J)) : vectorLetter j ∈ Set.range (X).p.degree := by
  cases j with
  | none => exact vector_zero_exists hk
  | some j => exact (vector_step_index hk j).exists

/-- The seven listed degrees give the whole basis, each exactly once. -/
def vectorEquiv : Option (J) ≃ (X).Index :=
  Equiv.ofBijective (fun j => (letter_mem hk j).choose) (by
    let f := fun j => (letter_mem hk j).choose
    have hi : Function.Injective f := fun i j e =>
      vectorLetter_injective ((letter_mem hk i).choose_spec.symm.trans
        ((congrArg (X).p.degree e).trans (letter_mem hk j).choose_spec))
    let : Fintype (X).Index := (A).alcoveFintype
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,le_antisymm
      (Fintype.card_le_of_injective _ hi) ?_⟩
    rw [← Module.finrank_eq_card_basis (X).p.basis]
    simpa using dimension_bound hk)

theorem degree_vectorEquiv (j : Option (J)) :
    (X).p.degree (vectorEquiv hk j) = vectorLetter j :=
  (letter_mem hk j).choose_spec

theorem vector_degree_injective : Function.Injective (X).p.degree := by
  intro i j e
  obtain ⟨i,rfl⟩ := (vectorEquiv hk).surjective i
  obtain ⟨j,rfl⟩ := (vectorEquiv hk).surjective j
  rw [degree_vectorEquiv,degree_vectorEquiv] at e
  exact congrArg _ (vectorLetter_injective e)

theorem vector_support (i : (X).Index) :
    (X).p.degree i = 0 ∨ ∃ j : J, (X).p.degree i = step j := by
  obtain ⟨i,rfl⟩ := (vectorEquiv hk).surjective i
  rw [degree_vectorEquiv]
  cases i with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨j,rfl⟩

theorem vector_degree_iff (x : Fin 2 → ℤ) :
    x ∈ Set.range (X).p.degree ↔ x = 0 ∨ ∃ j : J, x = step j := by
  constructor
  · rintro ⟨i,rfl⟩
    exact vector_support hk i
  rintro (rfl|⟨j,rfl⟩)
  · exact vector_zero_exists hk
  exact (vector_step_index hk j).exists

theorem vector_probe (b : Fin 2 → ℕ) :
    (T).probeValue k (A).integrableModule b = 1 + ∑ j, y k b j := by
  let : Fintype (A).integrableModule.obj.Index := (A).alcoveFintype
  let : Fintype (X).Index := (A).alcoveFintype
  rw [(T).probeValue_eq]
  change ∑ i, (T).probePhase k b ((T).dynkinCoordinates.symm ((X).p.degree i)) = _
  trans ∑ j : Option (J), (T).probePhase k b ((T).dynkinCoordinates.symm (vectorLetter j))
  · symm
    refine Fintype.sum_equiv (vectorEquiv hk) _ _ (fun j => ?_)
    rw [degree_vectorEquiv hk j]
  have e := (T).lattice_add 0 0
  rw [add_zero,left_eq_add] at e
  rw [Fintype.sum_option, vectorLetter, e]
  have hz : (T).probePhase k b 0 = 1 := map_one (weightExponential (T).levelForm.form
    ((T).shiftedLevel k) ((T).shiftWeight b))
  rw [hz, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  refine congrArg (1 + ·) (sum_congr rfl fun j _ => congrArg (letter k b j + ·) ?_)
  change (T).probePhase k b ((T).dynkinCoordinates.symm (-eps j)) = _
  have h : (T).dynkinCoordinates.symm (-eps j) = -(T).dynkinCoordinates.symm (eps j) :=
    eq_neg_of_add_eq_zero_left (by rw [← lattice_add,neg_add_cancel,e])
  rw [h]
  exact map_inv (weightExponential (T).levelForm.form ((T).shiftedLevel k)
    ((T).shiftWeight b)) (Multiplicative.ofAdd ((T).dynkinCoordinates.symm (eps j)))

end CatLib.WZW.TypeG
