/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:56:17 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculePath
public import CatLib.Modular.WZW.TypeE8Simple
public import CatLib.Modular.WZW.TypeE8Letter

/-! # The initial paths in the E₈ adjoint graph

Vertices 0 to 7 and 9 form three paths up to the highest root.
Raising on this part of the graph has exactly the behavior needed
for the minuscule path cancellation on the left tensor factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8.Early
open DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector WeightModule
open MinusculeOrbit TensorProduct MinusculePath
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {k : ℕ} {a : Weight .E₈ k}
local notation "D" => DynkinType.quantumDatum E₈ k
local notation "A" => a.alcoveModule
local notation "M" => E8Adjoint.adjoint k
local notation "B" => graph.basis (D) valid
local notation "U" => WeightModule.tensor (A) (M)

def node : Fin 9 → Fin 248 := ![0,1,2,3,4,5,6,7,9]
def parent : Fin 9 → Fin 9 := ![0,0,1,2,3,4,5,5,7]

theorem raising : ∀ (u : Fin 9) (i : Fin 8), arrow .pos i (node u) =
    if label (node u) i = -1 then some (node (parent u),0) else none := by decide +kernel

theorem raising₂ : ∀ (u : Fin 9) (i : Fin 8), graph.second .pos i (node u) = none := by
  decide +kernel

theorem right_raise (u : Fin 9) (i : Fin 8) (n : ℕ) (hn : 0 < n) :
    (M).obj.ρ (dp (D) .pos i n) ((M).p.basis (node u)) =
      if label (node u) i = -1 ∧ n = 1 then (M).p.basis (node (parent u)) else 0 := by
  change (graph.representation (D) valid).ρ _ ((B) (node u)) = _
  rw [graph.dp_basis]
  match n with
  | 1 =>
    have h : graph.column .pos i (node u) 1 =
        if label (node u) i = -1 then some (node (parent u),0) else none := raising u i
    simp only [h,and_true]
    split
    · change (graph.two (D))^0 • (B) _ = _
      rw [pow_zero,one_smul]
      rfl
    · rfl
  | 2 =>
    have h : graph.column .pos i (node u) 2 = none := raising₂ u i
    rw [h,ite_eq_right (by omega)]
    rfl
  | _+3 =>
    rw [ite_eq_right (by omega)]
    rfl

theorem right_zero (u : Fin 9) (i : Fin 8) (n : ℕ) (hn : 1 < n) :
    (M).obj.ρ (dp (D) .pos i n) ((M).p.basis (node u)) = 0 := by
  rw [right_raise u i n (by omega),ite_eq_right (by omega)]

variable {μ : Fin 8 → ℤ} {u : Fin 9} {x : a.alcoveModule.obj.V}
local notation "Z" => label (node u)

theorem term_proj (h : Left a μ (Z) x) :
    (U).p.proj μ (x ⊗ₜ[ℂ] (M).p.basis (node u)) = x ⊗ₜ[ℂ] (M).p.basis (node u) := by
  have hr : (M).p.proj (Z) ((M).p.basis (node u)) = (M).p.basis (node u) :=
    by
      rw [WeightBasis.proj_basis,ite_eq_left (show (M).p.degree (node u) = (Z) from rfl)]
  simpa only [sub_add_cancel] using proj_tmul (A) (M) h.proj hr

theorem term_raise (h : Left a μ (Z) x)
    (hh : ∀ i n, 1 < n → (A).obj.ρ (dp (D) .pos i n) x = 0)
    (i : Fin 8) (n : ℕ) (hn : 0 < n) :
    (U).obj.ρ (dp (D) .pos i n) (x ⊗ₜ[ℂ] (M).p.basis (node u)) =
      weight ((D).param i) ((Z) i) • ((A).obj.ρ (dp (D) .pos i n) x ⊗ₜ[ℂ] (M).p.basis (node u)) +
      x ⊗ₜ[ℂ] (M).obj.ρ (dp (D) .pos i n) ((M).p.basis (node u)) := by
  change (FiniteModuleRep.tensor (A).obj (M).obj).ρ _ _ = _
  by_cases he : n = 1
  · subst n
    have hw : HasWeight (D) (M).obj (Z) ((M).p.basis (node u)) := graph.toral_basis (D) valid (node u)
    rw [step_tensor (D) .pos i ((A).hasWeight_of_proj h.proj) hw,
      leftExp,rightExp,weight_zero,one_smul]
  rw [hh _ n (by omega),right_zero u i n (by omega),zero_tmul,tmul_zero,smul_zero,zero_add]
  by_cases hi : (Z) i = 1
  · refine kills_tensor (D) .pos i (hh i) (r := 0) ?_ (by omega)
    intro m hm
    rw [right_raise u i _ hm,ite_eq_right (by omega)]
  exact kills_tensor (D) .pos i (h.killed i hi) (right_zero u i) (by omega)

end CatLib.WZW.TypeE8.Early
