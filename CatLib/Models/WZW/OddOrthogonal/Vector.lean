/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:37:28 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Line
public import CatLib.Modular.WZW.OddOrthogonal.Double

/-! # The vector in the fermion centralizer of the odd orthogonal model -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType OrthogonalDiagram YoungDiagram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "L" => Weight (T) (K)
local notation "U" => spinNode hn
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "V" => vector hn (k:=K) (by omega)
local notation "O" => Weight.vacuum (T) (K)
variable {a b : TensorWeight hn}
local notation "A" => Subtype.val (diagrams hn a)
local notation "B'" => Subtype.val (diagrams hn b)
local notation "q" => halfStep hn (K)
local notation "κ" => shiftedLevel (T) (K)
open Real
open CategoryTheory MonoidalCategory FusionCenter Fermionic
local notation "M" => quantumModel (T) (K)
local notation "WC" => W (T) (K)
local notation "l" => Model.labels (M)
local notation "P" => RibbonCategory.ribbon (C:=WC)
open BraidTower Transitive
attribute [local instance] ClosedSimpleClasses.fusionCategory
local notation "Z" => LinePair.classes (odd_line hn)
local notation "S" => ClosedSimpleClasses.centralizer (Z)
variable [Fintype (SimpleClass (W (B n hn) (2*n+1)))]

def tensorLabels : TensorWeight hn ≃ SimpleClass (S).Category :=
  ((l).subtypeEquiv (p:=fun x => Even (x.val (U)))
    (fun x => ((odd_line hn).mem _).trans (neutral_line hn x) |>.symm)).trans
      (S).simpleEquiv.symm

omit [Fintype (SimpleClass (W (B n hn) (2*n+1)))] in
variable (a) in
theorem tensor_label :
    ((S).simpleEquiv (tensorLabels hn a)).val = l a.val := by
  rw [tensorLabels,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def vectorWeight : TensorWeight hn :=
  ⟨V,by simp [vector,spinNode,Fin.ext_iff,show n-1 ≠ 0 by omega]⟩

local notation "J" => tensorLabels hn (vectorWeight hn)
local notation "H" => Equiv.symm (tensorLabels hn)

theorem tensor_mult (i j : SimpleClass (S).Category) :
    fusionMultiplicity ℂ i.rep (J).rep j.rep = mult (V) ((H) i).val ((H) j).val := by
  obtain ⟨a,rfl⟩ := (tensorLabels hn).surjective i
  obtain ⟨b,rfl⟩ := (tensorLabels hn).surjective j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,ClosedSimpleClasses.multiplicity,tensor_label,
    tensor_label,tensor_label,mult_comm]
  exact fusionMultiplicity_congr ℂ ((M).repIso a.val) ((M).repIso (V)) ((M).repIso b.val)

theorem tensor_unit :
    ((H) (fusionUnitClass ℂ)).val = O := by
  apply (l).injective
  rw [← tensor_label,Equiv.apply_symm_apply,ClosedSimpleClasses.unit_label,quantumModel_labels_vacuum]

theorem tensor_returns : Edge (J).rep (J) (fusionUnitClass ℂ) := by
  rw [Edge,occurs_iff,Nat.pos_iff_ne_zero]
  change fusionMultiplicity ℂ (J).rep (J).rep _ ≠ 0
  rw [tensor_mult,mult_ne,Equiv.symm_apply_apply,tensor_unit,verlinde_unit]
  change (if (T).charge (K) (V) = (V) then (1:ℂ) else 0) ≠ 0
  rw [vector_charge,ite_eq_left rfl]
  exact one_ne_zero

theorem tensor_free (i j : SimpleClass (S).Category) :
    fusionMultiplicity ℂ i.rep (J).rep j.rep ≤ 1 := by
  rw [tensor_mult]
  generalize ((H) i).val = a
  generalize ((H) j).val = b
  suffices (T).verlinde (K) (V) a b = 1 ∨ (T).verlinde (K) (V) a b = 0 by
    rcases this with e|e
    · exact le_of_eq (Nat.cast_injective (R := ℂ) ((mult_cast ..).trans (e.trans Nat.cast_one.symm)))
    exact le_trans (le_of_eq (Nat.cast_injective (R := ℂ) ((mult_cast ..).trans
      (e.trans Nat.cast_zero.symm)))) (Nat.zero_le _)
  by_cases h : b = a
  · subst b
    rw [vector_verlinde_self]; split <;> simp
  rw [vector_verlinde _ _ _ _ h]; split <;> simp

theorem tensor_twist (i : SimpleClass (S).Category) :
    twistScalar ℂ ((S).restrictRibbon (P)) i = ((H) i).val.twist := by
  obtain ⟨a,rfl⟩ := (tensorLabels hn).surjective i
  rw [Equiv.symm_apply_apply,← factor_twist,tensor_label,odd_twist]

def tensor_vector :
    letI := BraidedFusionCategory.ofExisting ℂ (S).Category
    VectorData n (J) ((S).restrictRibbon (P)) q ((V).qdim : ℂ) (q^2) 1 := by
  let := BraidedFusionCategory.ofExisting ℂ (S).Category
  exact {
    rank := hn
    shape := fun _ => (H).trans (diagrams hn)
    even := fun _ => rfl
    unit := diagram_unit hn (tensor_unit hn)
    edge := by
      intro m i j
      rw [Edge,occurs_iff,Nat.pos_iff_ne_zero]
      change fusionMultiplicity ℂ i.rep (J).rep j.rep ≠ 0 ↔ _
      rw [tensor_mult,mult_ne]
      exact diagram_edge hn _ _
    returns := tensor_returns hn
    mult := tensor_free hn
    periodic := fun _ => rfl
    root := odd_root hn
    direction := .inl rfl
    sign := by rw [one_mul,odd_value]
    phase := by
      intro m i j u h
      rw [tensor_twist,tensor_twist,mul_one]
      exact move_twist hn h
    dim := by
      rw [factor_dim,tensor_label]
      exact quantumModel_qdim (T) _ (V)
    loop := odd_loop hn
    norm := odd_norm hn
    nontrivial := by
      intro e
      have h := congrArg Complex.re e
      simp at h
      linarith [(V).qdim_pos] }

end CatLib.WZW.TypeB
