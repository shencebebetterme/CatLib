/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:48:55 +08:00
-/
module

public import CatLib.Modular.WZW.E8Pair
public import CatLib.HopfAlgebra.Quantum.GradedSimple

/-! # Propagation and root lines of the E₈ adjoint graph

The two arrows of each selected edge act by nonzero scalars.
A sorted permutation of the labels certifies uniqueness of every
nonzero root line using only adjacent comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector WeightModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable (k : ℕ)
local notation "D" => DynkinType.quantumDatum E₈ k
local notation "X" => E8Adjoint.adjoint k
local notation "B" => graph.basis (D) valid
local notation "δ" => graph.two (D)

def zeroVertex (i : Fin 8) : Fin 248 := ⟨120+i.val,by omega⟩

theorem zero_vertices : ∀ a : Fin 248, label a = 0 ↔ ∃ i, a = zeroVertex i := by
  decide +kernel

theorem zero_label (i : Fin 8) : label (zeroVertex i) = 0 :=
  (zero_vertices _).mpr ⟨i,rfl⟩

theorem zero_injective : Function.Injective zeroVertex := by
  intro i j h
  have e := congrArg Fin.val h
  simp [zeroVertex] at e
  exact Fin.ext e

private def sorted : Fin 248 → Fin 248 :=
  ![120,121,122,123,124,125,126,127,128,150,157,165,173,181,10,240,
    77,85,93,101,109,136,224,228,46,231,52,59,234,58,65,72,
    236,64,71,80,88,164,172,180,187,12,179,186,194,15,193,200,
    18,206,22,27,117,143,151,158,166,174,9,239,70,79,87,95,
    103,129,242,84,92,100,108,116,196,202,208,24,207,213,28,218,
    33,38,212,217,32,222,37,44,227,43,50,57,137,145,153,161,
    169,6,171,178,185,192,14,184,191,199,17,198,205,21,211,26,
    31,243,91,99,107,115,244,98,106,114,245,105,113,246,112,247,
    0,135,1,134,142,2,133,141,149,3,132,140,148,156,4,216,
    221,36,226,42,49,230,48,56,63,233,55,62,69,76,241,78,
    86,94,102,110,190,197,204,20,203,210,25,215,30,35,209,214,
    29,219,34,40,223,39,45,51,131,139,147,155,163,5,118,144,
    152,160,168,177,8,238,73,81,89,96,104,130,220,225,41,229,
    47,54,232,53,61,68,235,60,67,75,83,159,167,176,183,11,
    175,182,189,13,188,195,16,201,19,23,111,138,146,154,162,170,
    7,237,66,74,82,90,97,119]

private def key (a : Fin 248) : ℤ :=
  if label a = 0 then (a.val : ℤ) else
    78125 * (label a 0 + 2) + 15625 * (label a 1 + 2) +
    3125 * (label a 2 + 2) + 625 * (label a 3 + 2) +
    125 * (label a 4 + 2) + 25 * (label a 5 + 2) +
    5 * (label a 6 + 2) + label a 7 + 2

theorem label_unique (i j : Fin 248) (hi : label i ≠ 0) (h : label j = label i) : j = i := by
  have hs : StrictMono (key ∘ sorted) := Fin.strictMono_iff_lt_succ.mpr (by decide +kernel)
  have he : Function.Surjective sorted := Finite.surjective_of_injective
    (Function.Injective.of_comp hs.injective)
  have h₁ : key j = key i := by simp only [key,h,ite_eq_right hi]
  obtain ⟨x,rfl⟩ := he i
  obtain ⟨y,rfl⟩ := he j
  exact congrArg sorted (hs.injective h₁)

private def connected (a : Fin 248) (i : Fin 8) : Bool :=
  match arrow .pos i a with
  | none => false
  | some (b,_) => decide (b < a) &&
    ((arrow .neg i b).map Prod.fst == some a)

private theorem links (a : Fin 248) (h : a ≠ 0) :
    ∃ (i : Fin 8) (b : Fin 248) (m n : ℕ), b < a ∧
      arrow .pos i a = some (b,m) ∧ arrow .neg i b = some (a,n) := by
  have ht : ∀ x : Fin 248, x ≠ 0 → ∃ j, connected x j = true := by decide +kernel
  obtain ⟨i,hi⟩ := ht a h
  unfold connected at hi
  split at hi
  · contradiction
  rename_i b m he
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hi
  have hn := hi.2
  cases e : arrow .neg i b with
  | none => simp [e] at hn
  | some p =>
    obtain ⟨z,n⟩ := p
    simp [e] at hn
    subst z
    exact ⟨i,b,m,n,hi.1,he,e⟩

theorem graph_action {s : Half} {i : Fin 8} {a b : Fin 248} {m : ℕ}
    (h : arrow s i a = some (b,m)) :
    (X).obj.ρ (dp (D) s i 1) ((B) a) = (δ) ^ m • (B) b := by
  change (graph.representation (D) valid).ρ _ _ = _
  rw [graph.dp_basis]
  have e : graph.column s i a 1 = some (b,m) := h
  rw [e]
  rfl

theorem graph_kill {s : Half} {i : Fin 8} {a : Fin 248} (h : arrow s i a = none) :
    (X).obj.ρ (dp (D) s i 1) ((B) a) = 0 := by
  change (graph.representation (D) valid).ρ _ _ = _
  rw [graph.dp_basis]
  have e : graph.column s i a 1 = none := h
  rw [e]
  rfl

variable (S : GradedSubmodule (E8Adjoint.adjoint k))

private theorem follow {s : Half} {i : Fin 8} {a b : Fin 248} {m : ℕ}
    (h : arrow s i a = some (b,m)) (ha : (B) a ∈ S.space) : (B) b ∈ S.space := by
  have hδ : (δ) ≠ 0 := E8Adjoint.two_ne k _
  apply (S.space.smul_mem_iff (pow_ne_zero m hδ)).mp
  rw [← graph_action k h]
  exact S.action (dp (D) s i 1) ((B) a) ha

theorem graph_connected (a : Fin 248) : (B) a ∈ S.space ↔ (B) 0 ∈ S.space := by
  by_cases h : a = 0
  · rw [h]
  obtain ⟨i,b,m,n,hb,u,v⟩ := links a h
  exact Iff.trans ⟨follow k S u,follow k S v⟩ (graph_connected b)
termination_by a.val
decreasing_by exact hb

theorem graph_top {a : Fin 248} (ha : (B) a ∈ S.space) : S.space = ⊤ := by
  have h := (graph_connected k S a).mp ha
  apply top_unique
  intro x _
  rw [← (B).sum_repr x]
  exact S.space.sum_mem fun i _ => S.space.smul_mem _ ((graph_connected k S i).mpr h)

end CatLib.WZW.TypeE8
