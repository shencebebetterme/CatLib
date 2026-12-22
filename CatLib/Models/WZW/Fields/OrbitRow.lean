/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:31:37 +08:00
-/
module

public import CatLib.Models.WZW.Fields.ShortOrbit
public import CatLib.Modular.WZW.SecondLayerCharacter

/-! # Character shifts with a single finite or affine reflection -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType Finset Module QuantumGroup.Lusztig WeightModule.Weyl
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {t : DynkinType} {k : ℕ} {J : Type} [Fintype J]
local notation "O" => Weight.vacuum t k
local notation "Z" => Equiv.symm (dynkinCoordinates t)
local notation "C₀" => t.characterBasis k

namespace OrbitRow
local notation "I" => Fin t.rank
local notation "P" => I → ℤ

theorem permute (d : J → P) (inj : Function.Injective d)
    (s : ∀ i j, ∃ u, d j - d j i • t.cartan i = d u) (w : t.WeylGroup) :
    ∃ e : Equiv.Perm J, ∀ j, t.onLattice w ((Z) (d j)) = (Z) (d (e j)) := by
  have word (l : List (I)) (j : J) : ∃ u, degree (t.quantumDatum 0) l (d j) = d u := by
    induction l with
    | nil => exact ⟨j,rfl⟩
    | cons i l ih =>
      obtain ⟨u,h⟩ := ih
      rw [degree_cons,h]
      exact s i u
  have invariant (j) : ∃ u, t.onLattice w ((Z) (d j)) = (Z) (d u) := by
    let := Fintype.ofFinite (t.realisation ℝ).idx
    obtain ⟨w,rfl⟩ := t.weylEquiv.surjective w
    obtain ⟨l,rfl⟩ := LieTheory.WeylWord.exists_word (t.base ℝ) w
    rw [← t.wordEval_unmap]
    obtain ⟨u,he⟩ := word (l.map (t.simpleIndex ℝ).symm) j
    refine ⟨u,t.dynkinCoordinates.injective ?_⟩
    rw [t.onLattice_word 0, Equiv.apply_symm_apply, Equiv.apply_symm_apply, he]
  choose f hf using invariant
  have h : Function.Injective f := by
    intro i j e
    have a := congrArg (t.onLattice w⁻¹) ((hf i).trans (by rw [e, ← hf]))
    rw [← onLattice_mul, inv_mul_cancel, onLattice_one, ← onLattice_mul, inv_mul_cancel,
      onLattice_one] at a
    exact inj ((Z).injective a)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp h), hf⟩

def row (k : ℕ) (x : P) :=
  t.shiftedRow k ((Z) x + t.weylVector)

theorem shift (a : Weight t k) (d : P) :
    t.shiftedRow k ((Z) d + a.shifted) = row (t := t) k (d + a.degree) := by
  rw [row,lattice_add,Weight.shifted_eq,add_assoc]
  rfl

theorem eval (x : P) (h : ∀ i, -1 ≤ x i) (l : t.signedLevel x ≤ (k:ℤ)+1) (c : Weight t k) :
    (C₀).repr (row (t := t) k x) c = if x = c.degree then 1 else 0 := by
  have u : (O).degree = 0 := by ext i; simp [Weight.degree,Weight.vacuum]
  have zero : (O).vector = 0 := by
    have e := t.lattice_add 0 0
    rw [add_zero,left_eq_add] at e
    exact (congrArg (Z) u).trans e
  have e : t.weylVector = (O).shifted := by rw [Weight.shifted_eq,zero,zero_add]
  unfold row
  rw [e]
  have hz (i) : 0 ≤ t.dynkinCoordinates ((Z) x + (O).shifted) i := by
    rw [coordinates_add,Pi.add_apply,Equiv.apply_symm_apply,Weight.coordinates_shifted]
    change 0 ≤ x i + ((0:ℕ) + (1:ℤ))
    have := h i
    omega
  have bound : (t.rootPairing ℝ).root' (t.base ℝ).highestRoot ((Z) x + (O).shifted :
      t.levelForm.lattice) ≤ (t.shiftedLevel k : ℝ) := by
    rw [Submodule.coe_add,map_add,t.highestRoot_apply]
    simp only [← t.dynkinCoordinates_apply,Equiv.apply_symm_apply]
    change _ + (t.rootPairing ℝ).root' (t.base ℝ).highestRoot (t.shiftWeight (O).val) ≤ _
    rw [highestRoot_shiftWeight,shiftedLevel,dualCoxeter]
    have p : t.level (O).val = 0 := by simp [Weight.vacuum,level]
    change (∑ i, x i * (t.comark i : ℤ)) ≤ _ at l
    simp_rw [mul_comm (x _)] at l
    have r : ∑ i, (t.comark i : ℝ) * x i ≤ (k:ℝ)+1 := by exact_mod_cast l
    rw [p]
    push_cast
    linarith
  rw [shiftedRow_repr _ _ _ hz bound,Weight.shifted_eq,Weight.shifted_eq,zero,zero_add]
  exact if_congr (Iff.trans (add_left_inj _) (Z).injective.eq_iff) rfl rfl

def reflect (t : DynkinType) (x : Fin t.rank → ℤ) (u : Option (Fin t.rank)) : Fin t.rank → ℤ :=
  match u with
  | none => x
  | some i => x - (x i + 1) • t.cartan i

def sign {α : Type} (u : Option α) : ℤ := if u.isSome then -1 else 1

theorem reflected (x : P) (u : Option (I)) :
    row (t := t) k x = (sign u : ℂ) • row k (t := t) (reflect t x u) := by
  cases u with
  | none => simp [sign,reflect]
  | some i =>
    have e : (Z) (reflect t x (some i)) + t.weylVector =
        t.onLattice (t.weylEquiv (t.wordEval [i])) ((Z) x + t.weylVector) := by
      apply t.dynkinCoordinates.injective
      rw [coordinates_add,Equiv.apply_symm_apply,t.onLattice_word 0,degree_cons,degree_nil]
      change reflect t x (some i) + t.dynkinCoordinates t.weylVector =
        t.dynkinCoordinates ((Z) x + t.weylVector) -
        t.dynkinCoordinates ((Z) x + t.weylVector) i • t.cartan i
      rw [coordinates_add,Equiv.apply_symm_apply,show t.dynkinCoordinates t.weylVector =
        fun _ => 1 from t.dynkinCoordinates.apply_symm_apply _,Pi.add_apply,reflect]
      abel
    unfold row
    rw [e,shiftedRow_reflect]
    simp [sign]

theorem top (a c : Weight t k) (p : a.val = t.adjointLabel)
    (ne : c ≠ a) (diff : a.degree + a.degree ≠ c.degree) :
    (C₀).repr (row (t := t) k (a.degree + a.degree)) c = 0 := by
  have lev : t.level a.val = 2 := by rw [p,level_adjointLabel]
  have u : t.signedLevel a.degree = 2 :=
    (t.signedLevel_cast a.val).trans (by rw [lev]; rfl)
  rcases a.property.eq_or_lt with e|e
  · let b : Weight t (k+2) := ⟨a.val+a.val,by rw [level_add]; omega⟩
    have d : a.degree + a.degree = b.degree := by
      ext i
      simp [Weight.degree,b]
    rw [d,row,show (Z) b.degree + t.weylVector = t.shiftWeight b.val from b.shifted_eq.symm,
      shiftedRow_shiftWeight,t.character_second_pair k a b e (by change a.val+a.val = _; rw [p]),
      ← characterBasis_apply,map_neg,Finsupp.neg_apply,Basis.repr_self,Finsupp.single_apply,
      ite_eq_right (Ne.symm ne),neg_zero]
  rw [eval _ (fun i => by
    change -1 ≤ (a.val i : ℤ) + a.val i
    omega) (by rw [map_add,u]; omega),ite_eq_right diff]

end OrbitRow
end CatLib.WZW
