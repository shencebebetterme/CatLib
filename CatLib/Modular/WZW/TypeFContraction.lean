/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:21:41 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFChain
public import CatLib.Modular.WZW.ClosedSummand

/-! # Highest tensors for the first four positive shifts in type F₄

Each step contributes a new simple tensor, pairing a lowered vector
on the left with the previous basis vector on the right. Its incoming
raising arrow cancels the outgoing arrow of the preceding partial sum.
The coefficient at the initial basis vertex is always the original
highest vector, so the resulting highest tensor is nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF.Chain
open DynkinType QuantumGroup QuantumGroup.Lusztig QuantumGroup.F4Vector WeightModule
open TensorProduct CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} {a : Weight .F₄ k}
local notation "D" => DynkinType.quantumDatum F₄ k
local notation "X" => a.alcoveModule
local notation "Y" => F4Short.module26 k
local notation "B" => graph.basis (D) valid
local notation "T" => WeightModule.tensor (X) (Y)

structure Partial (a : Weight .F₄ k) (r j : Fin 4) (d : Fin 4 → ℤ)
    (x y : a.alcoveModule.obj.V) (v : (a.alcoveModule.tensor (F4Short.module26 k)).obj.V) :
    Prop where
  le : j ≤ r
  linked : Linked a d x (-(j+1)) y
  degree : d + label (vertex j) = a.degree + label (vertex r)
  coeff : rightCoeff a.alcoveModule (F4Short.module26 k) v (vertex r) = a.alcoveVector
  proj : (a.alcoveModule.tensor (F4Short.module26 k)).p.proj (a.degree + label (vertex r)) v = v
  raise : ∀ i n, 0 < n → (a.alcoveModule.tensor (F4Short.module26 k)).obj.ρ
    (dp (F₄.quantumDatum k) .pos i n) v =
      if j ≠ 0 ∧ i = -j ∧ n = 1 then x ⊗ₜ[ℂ] graph.basis (F₄.quantumDatum k) valid
        (vertex (j-1)) else 0

namespace Partial
variable {r j : Fin 4} {d : Fin 4 → ℤ} {x y : a.alcoveModule.obj.V}
  {v : (a.alcoveModule.tensor (F4Short.module26 k)).obj.V}

private theorem coeff_tmul (x : a.alcoveModule.obj.V) (j r : Fin 4) :
    rightCoeff (X) (Y) (x ⊗ₜ[ℂ] (B) (vertex j)) (vertex r) =
      if j = r then x else 0 := by
  rw [rightCoeff_tmul]
  change (B).repr ((B) (vertex j)) (vertex r) • x = _
  have inj : vertex j = vertex r ↔ j = r :=
    ⟨fun h => Fin.ext (congrArg (fun u : Fin 26 => u.val) h),congrArg vertex⟩
  simp [Finsupp.single_apply,inj,ite_smul]

theorem start (a : Weight .F₄ k) (r : Fin 4) :
    Partial a r r a.degree a.alcoveVector 0
      (a.alcoveVector ⊗ₜ[ℂ] graph.basis (F₄.quantumDatum k) valid (vertex r)) := by
  have h := Linked.top a (-(r+1))
  refine ⟨le_rfl,h,rfl,?_,h.tensor_proj _,?_⟩
  · rw [coeff_tmul,ite_eq_left rfl]
  intro i n hn
  rw [h.tensor_raise r (by fin_cases r <;> decide) i n hn]
  simp

theorem advance (h : Partial a r j d x y v) (hj : j ≠ 0)
    (hz : (X).obj.ρ (dp (D) .neg (-j) 1) y = 0)
    (m : ℕ) (hm : d (-j) = (m : ℤ)) (hp : 0 < m)
    (hc : quantumInteger ℂ ((D).param (-j)) m ≠ 0) :
    ∃ z w, Partial a r (j-1) (d + displacement (D) .neg (-j) 1) z x w := by
  have ne : ∀ l : Fin 4, -l ≠ -(l+1) := by decide
  obtain ⟨z,hz'⟩ := h.linked.next (ne j) hz m hm hp hc
  have ht : j-1 < j := (show ∀ j : Fin 4, j ≠ 0 → j-1 < j by decide) j hj
  have hl := ht.trans_le h.le
  have he : label (vertex j) = label (vertex (j-1)) + displacement (D) .neg (-j) 1 :=
    graph.coord (D) valid (edge j hj)
  have hd : d + displacement (D) .neg (-j) 1 + label (vertex (j-1)) =
      a.degree + label (vertex r) := by
    rw [← h.degree,he,add_right_comm,add_assoc]
  let u : (T).obj.V := z ⊗ₜ[ℂ] (B) (vertex (j-1))
  refine ⟨z,v + u,⟨hl.le,?_,hd,?_,?_,?_⟩⟩
  · rw [sub_add_cancel]
    exact hz'
  · dsimp only [u]
    rw [map_add,Finsupp.add_apply,h.coeff,coeff_tmul,ite_eq_right hl.ne,add_zero]
  · dsimp only [u]
    rw [map_add,h.proj,← hd,hz'.tensor_proj]
  intro i n hn
  dsimp only [u]
  have n' : -j ≠ -(j-1) := by simpa using (ne (j-1)).symm
  rw [map_add,h.raise _ _ hn,hz'.tensor_raise (j-1) n' i n hn,← add_assoc]
  suffices (if j ≠ 0 ∧ i = -j ∧ n = 1 then x ⊗ₜ[ℂ] (B) (vertex (j-1)) else 0) +
      (if i = -j ∧ n = 1 then
        (weight ((D).param i) (label (vertex (j-1)) i) * -weight ((D).param i) (-1)) •
          (x ⊗ₜ[ℂ] (B) (vertex (j-1))) else 0) = 0 by rw [this,zero_add]
  by_cases e : i = -j ∧ n = 1
  · rw [ite_eq_left ⟨hj,e⟩,ite_eq_left e,e.1,edge_weight j hj,mul_neg,← weight_add,
      add_neg_cancel,weight_zero,neg_smul,one_smul,add_neg_cancel]
  · simp [hj,e]

theorem finish {hk : 1 ≤ k} {b : Weight .F₄ (k+1)}
    (h : Partial a r 0 d x y v) (he : b.degree = a.degree + label (vertex r)) {m : ℕ}
    (f : Fin m → Weight .F₄ (k+1))
    (e : a.integrableModule ⊗ (vector hk).integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = b := by
  let M := a.integrableModule ⊗ (vector hk).integrableModule
  let g : M.obj ≅ (T) := whiskerLeftIso (X) (vectorIso hk)
  let w := g.inv.val.hom.hom v
  refine Weight.occurs_of_highest hk b («X» := M) (v := w)
    (Weight.gradedHighest_of_killed («X» := M) b ?_ ?_ ?_) f e
  · have eq := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (WeightModule.comm g.inv b.degree)) v
    exact eq.trans (congrArg g.inv.val.hom.hom (show (T).p.proj b.degree v = v by
      rw [he,h.proj]))
  · intro hz
    have eq : g.hom.val.hom.hom w = v :=
      congrArg (fun l : (T) ⟶ (T) => l.val.hom.hom v) g.inv_hom_id
    have hc := h.coeff
    rw [← eq,hz,map_zero,map_zero,Finsupp.zero_apply] at hc
    exact a.alcoveVector_highest.ne_zero hc.symm
  intro i n hn
  have eq := g.inv.val.comm (dp (D) .pos i n) v
  rw [h.raise i n hn,ite_eq_right (fun he => he.1 rfl),map_zero] at eq
  exact eq.symm

end Partial
end CatLib.WZW.TypeF.Chain
