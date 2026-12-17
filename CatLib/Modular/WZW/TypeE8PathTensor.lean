/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:58:13 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Path

/-! # Highest tensors for early adjoint shifts

Start at the prescribed root vertex. Each upward edge is cancelled
by a lowering on the left tensor factor. The coefficient at the
starting vertex is preserved by every such correction.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8.Early
open DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.E8Vector WeightModule
open CategoryTheory MonoidalCategory MinusculePath
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {k l : ℕ} {a : Weight .E₈ k}
local notation "D" => DynkinType.quantumDatum E₈ k
local notation "A" => a.alcoveModule
local notation "M" => E8Adjoint.adjoint k
local notation "U" => WeightModule.tensor (A) (M)

/-- An upward path from the current vertex to the top. -/
inductive Path (μ : Fin 8 → ℤ) : Fin 9 → Prop
  | top {u} (h : ∀ i, label (node u) i ≠ -1) : Path μ u
  | up {u} (i : Fin 8) (hm : μ i = 0)
      (hi : label (node u) i = -1) (hu : ∀ j, label (node u) j = -1 → j = i)
      (he : label (node (parent u)) = label (node u) + E₈.cartan i)
      (hs : ∀ j, label (node (parent u)) j = -1 → label (node u) j = 0)
      (rest : Path μ (parent u)) : Path μ u

structure Partial (a : Weight .E₈ k) (μ : Fin 8 → ℤ) (r u : Fin 9)
    (x : a.alcoveModule.obj.V) (v : (a.alcoveModule.tensor (E8Adjoint.adjoint k)).obj.V) :
    Prop where
  left : Left a μ (label (node u)) x
  height : E₈.height (label (node r)) ≤ E₈.height (label (node u))
  coeff : rightCoeff a.alcoveModule (E8Adjoint.adjoint k) v (node r) = a.alcoveVector
  proj : (a.alcoveModule.tensor (E8Adjoint.adjoint k)).p.proj μ v = v
  raise : ∀ i n, 0 < n → (a.alcoveModule.tensor (E8Adjoint.adjoint k)).obj.ρ
    (dp (E₈.quantumDatum k) .pos i n) v =
    x ⊗ₜ[ℂ] (E8Adjoint.adjoint k).obj.ρ (dp (E₈.quantumDatum k) .pos i n)
      ((E8Adjoint.adjoint k).p.basis (node u))

namespace Partial
variable {μ : Fin 8 → ℤ} {r u : Fin 9} {x : a.alcoveModule.obj.V}
  {v : (a.alcoveModule.tensor (E8Adjoint.adjoint k)).obj.V}
local notation "Z" => label (node u)

theorem start (a : Weight .E₈ k) (r : Fin 9) :
    Partial a (a.degree + label (node r)) r r a.alcoveVector
      (a.alcoveVector ⊗ₜ[ℂ] (E8Adjoint.adjoint k).p.basis (node r)) := by
  let h := Left.top a (label (node r))
  refine ⟨h,le_rfl,?_,term_proj h,?_⟩
  · rw [rightCoeff_tmul,Module.Basis.repr_self,Finsupp.single_eq_same,one_smul]
  intro i n hn
  rw [term_raise h (fun j m hm => a.alcoveVector_highest.killed j m (by omega)) i n hn,
    a.alcoveVector_highest.killed _ _ hn,TensorProduct.zero_tmul,smul_zero,zero_add]

theorem advance (h : Partial a μ r u x v) (i : Fin 8)
    (hm : μ i = 0) (hi : (Z) i = -1) (hu : ∀ j, (Z) j = -1 → j = i)
    (he : label (node (parent u)) = (Z) + E₈.cartan i)
    (hs : ∀ j, label (node (parent u)) j = -1 → (Z) j = 0) :
    ∃ y w, Partial a μ r (parent u) y w := by
  have hz : label (node (parent u)) i = 1 := by
    rw [he,Pi.add_apply,hi,E₈.cartan_diag]; decide
  have hl : E₈.height (label (node r)) < E₈.height (label (node (parent u))) := by
    rw [he,map_add,E₈.height_simple]
    exact lt_of_le_of_lt h.height (lt_add_of_pos_right _ (by have := E₈.d_pos i; positivity))
  have ne : node (parent u) ≠ node r := fun h => hl.ne (by rw [h])
  obtain ⟨y,hL,hy⟩ := h.left.next (Or.inl hm) hi he hs
  have high (j : Fin 8) (n : ℕ) (hn : 1 < n) : (A).obj.ρ (dp (D) .pos j n) y = 0 := by
    rw [hy _ _ (by omega),ite_eq_right (by omega)]
  let z : (U).obj.V := y ⊗ₜ[ℂ] (M).p.basis (node (parent u))
  refine ⟨y,v+z,hL,hl.le,?_,?_,?_⟩
  · dsimp only [z]
    rw [map_add,Finsupp.add_apply,h.coeff,rightCoeff_tmul,Module.Basis.repr_self]
    change a.alcoveVector + (Finsupp.single (node (parent u)) (1 : ℂ)) (node r) • y = _
    rw [Finsupp.single_eq_of_ne ne.symm,zero_smul,add_zero]
  · dsimp only [z]
    rw [map_add,h.proj,term_proj hL]
  intro j n hn
  dsimp only [z]
  rw [map_add,h.raise _ _ hn,term_raise hL high _ _ hn,← add_assoc,
    right_raise u j n hn,hy _ _ hn]
  by_cases e : j = i ∧ n = 1
  · rcases e with ⟨rfl,rfl⟩
    rw [ite_eq_left ⟨hi,rfl⟩,ite_eq_left ⟨rfl,rfl⟩,hz,TensorProduct.smul_tmul',
      smul_smul,mul_neg,← weight_add,add_neg_cancel,weight_zero,neg_smul,one_smul]
    change x ⊗ₜ[ℂ] (M).p.basis (node (parent u)) + -(x ⊗ₜ[ℂ] (M).p.basis (node (parent u))) + _ = _
    rw [add_neg_cancel,zero_add]
  rw [ite_eq_right (fun h' => e ⟨hu _ h'.1,h'.2⟩),ite_eq_right e,
    TensorProduct.tmul_zero,TensorProduct.zero_tmul,smul_zero,zero_add,zero_add]

theorem finish (hk : 2 ≤ k) {c : Weight .E₈ l}
    (h : Partial a c.degree r u x v) (hu : ∀ i, (Z) i ≠ -1) :
    ∃ w, GradedHighest c.val (a.integrableModule ⊗ (adjoint hk).integrableModule).obj w := by
  let N := a.integrableModule ⊗ (adjoint hk).integrableModule
  let g : N.obj ≅ (U) := whiskerLeftIso (A) (adjointIso hk)
  let w := g.inv.val.hom.hom v
  refine ⟨w, Weight.gradedHighest_of_killed (X := N) c ?_ ?_ ?_⟩
  · have eq := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (WeightModule.comm g.inv c.degree)) v
    exact eq.trans (congrArg g.inv.val.hom.hom h.proj)
  · intro hz
    have eq : g.hom.val.hom.hom w = v :=
      congrArg (fun m : (U) ⟶ (U) => m.val.hom.hom v) g.inv_hom_id
    have hc := h.coeff
    rw [← eq,hz,map_zero,map_zero,Finsupp.zero_apply] at hc
    exact a.alcoveVector_highest.ne_zero hc.symm
  intro i n hn
  have eq := g.inv.val.comm (dp (D) .pos i n) v
  rw [h.raise i n hn,right_raise u i n hn,ite_eq_right (fun he => hu i he.1),
    TensorProduct.tmul_zero,map_zero] at eq
  exact eq.symm

theorem highest (hk : 2 ≤ k) (a : Weight .E₈ k) (c : Weight .E₈ l)
    (r : Fin 9) (he : c.degree = a.degree + label (node r)) (h : Path c.degree r) :
    ∃ w, GradedHighest c.val (a.integrableModule ⊗ (adjoint hk).integrableModule).obj w := by
  have go (u : Fin 9) (hu : Path c.degree u) :
      ∀ x v, Partial a c.degree r u x v →
        ∃ w, GradedHighest c.val (a.integrableModule ⊗ (adjoint hk).integrableModule).obj w := by
    induction hu with
    | top ht =>
      exact fun _ _ p => finish hk p ht
    | up i hm hi hu he hs _ ih =>
      intro x v p
      obtain ⟨y,w,g⟩ := p.advance i hm hi hu he hs
      exact ih y w g
  exact go _ h _ _ (he.symm ▸ start a r)

end Partial
end CatLib.WZW.TypeE8.Early
