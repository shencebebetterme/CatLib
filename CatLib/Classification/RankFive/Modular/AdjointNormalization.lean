/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:24:26 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointDimensions
public import CatLib.FusionCategory.Unitarity.Forms.Rescaling

/-! # Normalizing the generator graph of the adjoint A₂ sector

The unit fixes the scale at vertex 0. The loop at 1 fixes the
generator scale. The edges from 1 to 3, from 1 to 2 and from 2 to 4
then fix the other three scales. These choices are simultaneous and
do not make any positivity assumptions on the initial forms.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory Category Limits MonoidalCategory ContravariantTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} {D : ContravariantTensor C}

/-- The simple channel for a directed edge of the generator graph. -/
abbrev EdgeForm (e : Fin 5 ≃ SimpleClass C) (s : D.SimpleForms) (i j : Fin 5) (c : ℂˣ) :=
  D.Channel (s (e j)) (D.tensor (s (e i)) (s (e 3))) c

def IsometricEdge (e : Fin 5 ≃ SimpleClass C) (s : D.SimpleForms) (i j : Fin 5) : Prop :=
  D.Isometric (s (e j)) (D.tensor (s (e i)) (s (e 3)))

variable (h : categoryTable ℂ e = rule)
include h

theorem edge_form (s : D.SimpleForms) (i j : Fin 5) (m : rule i 3 j = 1) :
    ∃ c, Nonempty (EdgeForm e s i j c) :=
  channel_of_rank _ _ ((multiplicity h i j).trans m)

omit h in
private theorem unit_edges (s : D.SimpleForms) (u : (e 0).rep ≅ 𝟙_ C)
    (a : D.adj (s (e 0)) D.one u.hom = u.inv) :
    D.Admissible s D.one ∧ IsometricEdge e s 0 3 := by
  refine ⟨(D.simple s (e 0)).pull u.symm (D.adj_inv a),?_⟩
  let v := (u ⊗ᵢ Iso.refl (e 3).rep) ≪≫ λ_ (e 3).rep
  have adj : D.adj (D.tensor (s (e 0)) (s (e 3))) (s (e 3)) v.hom = v.inv := by
    dsimp only [v,Iso.trans_hom,Iso.trans_inv,tensorIso_hom,tensorIso_inv,Iso.refl_hom,Iso.refl_inv]
    rw [D.adj_comp _ (D.tensor D.one (s (e 3))),D.adj_leftUnitor,D.adj_tensor,a,D.adj_id]
  exact ⟨{ toRetract := Retract.ofIso v.symm
           adj_i := by simpa [Retract.ofIso] using D.adj_inv adj
           adj_r := by simpa [Retract.ofIso] using adj }⟩

/-- Start an isometric normalization from arbitrary nondegenerate forms. -/
theorem normalized_edges (s₀ : D.SimpleForms) :
    ∃ s : D.SimpleForms, D.Admissible s D.one ∧ IsometricEdge e s 0 3 ∧
      IsometricEdge e s 1 1 ∧ IsometricEdge e s 1 2 ∧ IsometricEdge e s 1 3 ∧
      IsometricEdge e s 2 4 := by
  classical
  let u : (e 0).rep ≅ 𝟙_ C := by rw [unit h]; exact fusionUnitClassRepIso ℂ
  let s := Function.update s₀ (e 0) (D.pull D.one u)
  obtain ⟨a,⟨A⟩⟩ := edge_form h s 1 1 (by decide)
  obtain ⟨b,⟨B⟩⟩ := edge_form h s 1 2 (by decide)
  obtain ⟨c,⟨K⟩⟩ := edge_form h s 1 3 (by decide)
  obtain ⟨d,⟨L⟩⟩ := edge_form h s 2 4 (by decide)
  let w : Fin 5 → ℂˣ := ![1,c⁻¹,c⁻¹*a⁻¹*b,a⁻¹,c⁻¹*a⁻¹*b*a⁻¹*d]
  let t : D.SimpleForms := fun i => D.scale (w (e.symm i)) (s i)
  have edge {i j : Fin 5} {z : ℂˣ} (v : EdgeForm e s i j z)
      (eq : w i * w 3 * z = w j) : IsometricEdge e t i j := by
    simp only [IsometricEdge,t,e.symm_apply_apply,D.tensor_scale]
    exact v.rescale _ _ eq
  obtain ⟨one,init⟩ := unit_edges t u (by
    simp only [t,e.symm_apply_apply,show w 0 = 1 by rfl,D.scale_one,s,Function.update_self]
    exact D.adj_pull _ _)
  refine ⟨t,one,init,edge A ?_,edge B rfl,edge K ?_,edge L rfl⟩
  · change c⁻¹ * a⁻¹ * a = c⁻¹
    rw [mul_assoc,inv_mul_cancel,mul_one]
  · change c⁻¹ * a⁻¹ * c = a⁻¹
    rw [mul_right_comm,inv_mul_cancel,one_mul]

end CatLib.AdjointThreeFour
