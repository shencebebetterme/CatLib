/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:33:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Network.Basic

/-! # Gluing along ports is matrix multiplication on counts of vertex colorings -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}
open Diagram Colors
open scoped Classical
namespace Network
variable (G : Network a b)

private theorem factor {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (e : C ≃ A ⊕ B) (F : (C → Bool) → ℕ)
    (g : (A → Bool) → ℕ) (h : (B → Bool) → ℕ)
    (p : ∀ u, F u = g (u ∘ e.symm ∘ Sum.inl) * h (u ∘ e.symm ∘ Sum.inr)) :
    ∑ u, F u = (∑ v, g v) * (∑ w, h w) := by
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (fun v w => g v * h w)]
  exact Fintype.sum_equiv ((Equiv.arrowCongr e (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow A B Bool)) _ _ p

theorem matrix_tensor (H : Network x y) : (G.tensor H).matrix = G.matrix ⊗ₘ H.matrix := by
  funext i j
  erw [tensor_apply]
  unfold matrix
  apply factor (A := G.V) (B := H.V) (C := (G.tensor H).V) (Equiv.refl _)
  intro u
  simp only [val,tensor,respects_append,respects_map,Ports.read,Ports.read_map]
  have sep {A B : Type} (a : A) (b : B) (p : A × B) : (a,b) = p ↔ a = p.1 ∧ b = p.2 :=
    ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun e => Prod.ext e.1 e.2⟩
  simp only [sep,Equiv.refl_symm,Equiv.coe_refl,Function.id_comp]
  split_ifs <;> grind

private theorem val_seq (H : Network b y) (u : G.V ⊕ H.V → Bool)
    (i : (a.obj (palette I)).carrier) (j : (y.obj (palette I)).carrier) :
    (G.seq H).val u i j =
      ∑ k, G.val (u ∘ Sum.inl) i k * H.val (u ∘ Sum.inr) k j := by
  rw [Fintype.sum_eq_single (G.output.read (u ∘ Sum.inl))]
  · simp only [val,seq,respects_append,respects_map,respects_edges,Ports.read_map]
    split_ifs <;> grind
  · intro k h
    simp [val,Ne.symm h]

theorem matrix_seq (H : Network b y) : (G.seq H).matrix = G.matrix ≫ H.matrix := by
  funext i j
  rw [Colors.comp_apply]
  unfold matrix
  simp_rw [val_seq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply factor (A := G.V) (B := H.V) (C := (G.seq H).V) (Equiv.refl _)
  intro; rfl

theorem matrix_box (a b : Boundary I) :
    (box a b).matrix = (Diagram.box a b).ink := by
  change (box a b).matrix = a.join blank paint ≫ paint.map _ ≫ b.split blank paint
  rw [join_pull,split_push,paint_map]
  erw [id_comp]
  funext i j
  rw [Colors.comp_apply]
  unfold matrix
  let E : ((box a b).V → Bool) ≃ two.carrier := Equiv.funUnique Unit Bool
  apply Fintype.sum_equiv E
  intro u
  simp only [val,box,Respects,List.not_mem_nil,implies_true,true_and,
    Ports.read_constant,pull,push]
  change (if _ ∧ _ then (1 : ℕ) else 0) =
    (if mono blank a (u ()) = i then 1 else 0) * (if mono blank b (u ()) = j then 1 else 0)
  split_ifs <;> grind

@[simp] theorem matrix_wire (i : I) : (Network.wire i).matrix = 𝟙 _ := by
  have h : Network.wire i = box (.wire i) (.wire i) := rfl
  rw [h,matrix_box]
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = _
  simp

@[simp] theorem matrix_null : (null (I := I)).matrix = 𝟙 _ := by
  funext i j
  change (∑ u : Empty → Bool, null.val u i j) = (𝟙 (𝟙_ Colors)) i j
  change Unit at i j
  cases i; cases j
  rw [id_unit,Fintype.sum_unique]
  simp [val,null,Respects,Ports.read]

end Network
end CatLib.StringDiagram
