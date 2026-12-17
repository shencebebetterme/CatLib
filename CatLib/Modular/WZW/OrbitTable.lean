/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:25:06 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBOrbit
public import CatLib.Modular.WZW.MinusculeFusion
public import CatLib.Modular.WZW.MinusculeMultiplicity
public import CatLib.Modular.WZW.AlcoveCharacter

/-! # Certifying explicit Weyl orbit tables

An injective table containing a given highest weight enumerates its
orbit precisely if simple reflections preserve the table and the only
dominant entry is the designated one. For minuscule weights this gives
the probe and fusion formulas in terms of the table entries.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory DynkinType QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} {J : Type}

structure OrbitTable (a : Weight t k) (d : J → Fin t.rank → ℤ) : Prop where
  injective : Function.Injective d
  top : ∃ j, a.degree = d j
  dominant : ∀ j, (∀ i, 0 ≤ d j i) → a.degree = d j
  reflect : ∀ i j, ∃ u, reflectedDegree (t.quantumDatum 0) i (d j) = d u

namespace OrbitTable
variable {a : Weight t k} {d : J → Fin t.rank → ℤ} (h : OrbitTable a d)
include h

theorem mem (j : J) :
    t.dynkinCoordinates.symm (d j) ∈ Set.range a.translate := by
  obtain ⟨w,hw,_⟩ := t.dominant_representative (t.dynkinCoordinates.symm (d j))
  obtain ⟨u,he⟩ := t.onLattice_family d h.reflect w j
  rw [he, Equiv.apply_symm_apply] at hw
  rw [← h.dominant u hw] at he
  refine ⟨w⁻¹, ?_⟩
  change t.onLattice w⁻¹ (t.dynkinCoordinates.symm a.degree) = _
  rw [← he, ← onLattice_mul, inv_mul_cancel, onLattice_one]

theorem orbit (x : a.Orbit) : ∃ j, t.dynkinCoordinates x.val = d j := by
  obtain ⟨_,w,rfl⟩ := x
  obtain ⟨j,hj⟩ := h.top
  obtain ⟨u,he⟩ := t.onLattice_family d h.reflect w j
  rw [← hj] at he
  refine ⟨u,?_⟩
  change t.dynkinCoordinates (t.onLattice w (t.dynkinCoordinates.symm a.degree)) = _
  rw [he,Equiv.apply_symm_apply]

def equiv : J ≃ a.Orbit :=
  Equiv.ofBijective (fun j => ⟨_,h.mem j⟩) (by
    constructor
    · intro i j e
      exact h.injective (t.dynkinCoordinates.symm.injective (congrArg Subtype.val e))
    · intro x
      obtain ⟨j,hj⟩ := h.orbit x
      exact ⟨j,Subtype.ext (t.dynkinCoordinates.eq_symm_apply.mpr hj).symm⟩)

theorem shift_iff (b c : Weight t k) :
    c.shifted - b.shifted ∈ Set.range a.translate ↔ ∃ j, c.degree = b.degree + d j := by
  rw [Weight.shifted_eq, Weight.shifted_eq, add_sub_add_right_eq_sub]
  have he (j : J) : t.dynkinCoordinates (c.vector - b.vector) = d j ↔
      c.degree = b.degree + d j := by
    rw [← Equiv.eq_symm_apply, sub_eq_iff_eq_add', ← t.dynkinCoordinates.symm.injective.eq_iff
      (a := c.degree) (b := b.degree + d j), t.lattice_add]
    rfl
  constructor
  · intro e
    obtain ⟨j,hj⟩ := h.orbit ⟨_,e⟩
    exact ⟨j,(he j).mp hj⟩
  · rintro ⟨j,hj⟩
    rw [t.dynkinCoordinates.eq_symm_apply.mpr ((he j).mpr hj)]
    exact h.mem j

variable (ha : a.IsMinuscule)
include ha

theorem summand (hk : 1 ≤ k) (b : Weight t k) (c : Weight t (k+1))
    (f : c.closedModule hk ⟶ b.integrableModule ⊗ a.integrableModule) (hf : f ≠ 0) :
    ∃ j : J, c.degree = b.degree + d j := by
  obtain ⟨ν,e⟩ := Weight.minuscule_summand hk b a ha c f hf
  obtain ⟨j,hj⟩ := h.orbit ν
  exact ⟨j,hj ▸ e⟩

theorem verlinde (b c : Weight t k) :
    t.verlinde k a b c = if ∃ j : J, c.degree = b.degree + d j then 1 else 0 := by
  rw [a.verlinde_minuscule ha]
  simp only [h.shift_iff b c]

theorem probe [Fintype J] (b : Fin t.rank → ℕ) :
    t.probeValue k a.integrableModule b =
      ∑ j, t.probePhase k b (t.dynkinCoordinates.symm (d j)) := by
  let : Fintype a.integrableModule.obj.Index := a.alcoveFintype
  let : Fintype (a.simpleModule a.realizable).Index := a.alcoveFintype
  let : Fintype a.Orbit := a.orbitFintype
  let : Fintype (a.minusculeModule ha).Index := a.orbitFintype
  rw [t.probeValue_eq]
  refine (Weight.sum_degree_iso (a.simpleIsoMinuscule a.realizable ha)
    (fun m => t.probePhase k b (t.dynkinCoordinates.symm m))).trans ?_
  symm
  refine Fintype.sum_equiv h.equiv _ _ fun j => ?_
  change _ = t.probePhase k b (t.dynkinCoordinates.symm
    (t.dynkinCoordinates (t.dynkinCoordinates.symm (d j))))
  rw [Equiv.symm_apply_apply]

end OrbitTable
end CatLib.WZW
