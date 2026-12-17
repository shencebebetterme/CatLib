/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:09:11 +08:00
-/
module

public import CatLib.Modular.WZW.TypeASubsets
public import CatLib.Modular.WZW.CharacterWeights

/-! # Weyl orbits of the exterior labels

The degree of the initial subset is the dominant representative. Swaps
preserve cardinality, and the degree recovers a subset of fixed size.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeA
open DynkinType Finset QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
local notation "T" => A n hn
local notation "J" => Fin (n+1)

private theorem subset_word (l : List (Fin n)) (s : Finset J) :
    ∃ u : Finset J, u.card = s.card ∧
      Weyl.degree ((T).quantumDatum 0) l (subsetDegree s) = subsetDegree u := by
  induction l with
  | nil => exact ⟨s,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨u,hc,he⟩ := ih
    rw [Weyl.degree_cons, he, reflect_subset]
    exact ⟨_,(card_map _).trans hc,rfl⟩

def subsetWeight (s : Finset J) : (T).levelForm.lattice :=
  (T).dynkinCoordinates.symm (subsetDegree s)

theorem onLattice_subset (w : (T).WeylGroup) (s : Finset J) :
    ∃ u : Finset J, u.card = s.card ∧ (T).onLattice w (subsetWeight hn s) = subsetWeight hn u := by
  let := Fintype.ofFinite ((T).realisation ℝ).idx
  obtain ⟨w,rfl⟩ := (T).weylEquiv.surjective w
  obtain ⟨l,rfl⟩ := LieTheory.WeylWord.exists_word ((T).base ℝ) w
  rw [← (T).wordEval_unmap]
  obtain ⟨u,hc,he⟩ := subset_word hn (l.map ((T).simpleIndex ℝ).symm) s
  refine ⟨u,hc,(T).dynkinCoordinates.injective ?_⟩
  rw [(T).onLattice_word 0, subsetWeight, subsetWeight, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, he]

theorem exterior_vector (r : ℕ) :
    (exterior hn hk r).vector = subsetWeight hn (initial n r) := by
  rw [subsetWeight, initial_degree hn hk]
  rfl

theorem subset_mem (s : Finset J) :
    subsetWeight hn s ∈ Set.range (exterior hn hk s.card).translate := by
  obtain ⟨w,hw,_⟩ := (T).dominant_representative (subsetWeight hn s)
  obtain ⟨u,hc,he⟩ := onLattice_subset hn w s
  rw [he, subsetWeight, Equiv.apply_symm_apply] at hw
  rw [dominant_initial u hw, hc, ← exterior_vector hn hk] at he
  refine ⟨w⁻¹, ?_⟩
  change (T).onLattice w⁻¹ (exterior hn hk s.card).vector = _
  rw [← he, ← onLattice_mul, inv_mul_cancel, onLattice_one]

def subsetOrbit {r : ℕ} (s : {s : Finset J // s.card = r}) : (exterior hn hk r).Orbit :=
  ⟨subsetWeight hn s.val, by have h := subset_mem hn hk s.val; rw [s.property] at h; exact h⟩

theorem subsetOrbit_surjective {r : ℕ} (hr : r ≤ n+1) :
    Function.Surjective (subsetOrbit hn hk (r := r)) := by
  rintro ⟨_,w,rfl⟩
  obtain ⟨s,hc,he⟩ := onLattice_subset hn w (initial n r)
  refine ⟨⟨s, hc.trans (card_initial hr)⟩, Subtype.ext ?_⟩
  rw [← exterior_vector hn hk] at he
  exact he.symm

def exteriorEquiv {r : ℕ} (hr : r ≤ n+1) :
    {s : Finset J // s.card = r} ≃ (exterior hn hk r).Orbit :=
  Equiv.ofBijective (subsetOrbit hn hk) ⟨by
    intro s u e
    have he : (T).dynkinCoordinates.symm (subsetDegree s.val) =
        (T).dynkinCoordinates.symm (subsetDegree u.val) := congrArg Subtype.val e
    exact Subtype.ext (subsetDegree_inj (s.property.trans u.property.symm)
      ((T).dynkinCoordinates.symm.injective he)), subsetOrbit_surjective hn hk hr⟩

theorem vector_orbit (x : (exterior hn hk 1).Orbit) :
    ∃ j : J, (T).dynkinCoordinates x.val = eps j := by
  obtain ⟨⟨s,hc⟩,rfl⟩ := subsetOrbit_surjective hn hk (show 1 ≤ n+1 by omega) x
  obtain ⟨j,rfl⟩ := card_eq_one.mp hc
  exact ⟨j,by change (T).dynkinCoordinates (subsetWeight hn {j}) = _; simp [subsetWeight,subsetDegree]⟩

theorem vector_mem (j : J) :
    (T).dynkinCoordinates.symm (eps j) ∈ Set.range (exterior hn hk 1).translate := by
  simpa [subsetWeight,subsetDegree] using subset_mem hn hk {j}

end CatLib.WZW.TypeA
