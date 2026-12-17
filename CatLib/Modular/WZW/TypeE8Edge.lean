/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:13:12 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Count
public import CatLib.Modular.WZW.NegationDual
public import CatLib.Modular.WZW.PhaseTests

/-! # Multiplicity one and signs away from the diagonal -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k


theorem adjoint_self_dual : Nonempty ((V).integrableModuleᘁ ≅ (V).integrableModule) := by
  apply Weight.selfDual_of_negation
  intro i
  apply (adjoint_degree_iff hk _).mpr
  rcases adjoint_support hk i with e|⟨⟨s,j⟩,e⟩
  · exact Or.inl (by rw [e,neg_zero])
  · exact Or.inr ⟨(!s,j),by rw [e]; cases s <;> simp [step]⟩

namespace Row
variable {hk} {a : Weight E₈ k} (r : Row hk a)
local notation "J" => Bool × Fin 120

theorem label_of_map (c : L) (f : c.integrableModule ⟶ a.integrableModule ⊗ (V).integrableModule)
    (hf : f ≠ 0) : ∃ i, r.label i = closedLabel c := by
  have : Simple c.integrableModule := c.simple_integrableModule
  have : Mono f := mono_of_nonzero_from_simple hf
  let F := TypeOne.forget (E₈.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (E₈.restricted k)
  have inj : Function.Injective (F.map f).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  exact r.label_of_highest (closedLabel c) (c.alcoveVector_highest.map f.hom
    (fun e => c.alcoveVector_highest.ne_zero (inj (e.trans (map_zero _).symm))))

theorem inclusion (x : W) (h : r.Matches x) (ho : ∃ i, r.label i = x) :
    ∃ f : x.closedModule (K) ⟶ a.integrableModule ⊗ (V).integrableModule, f ≠ 0 := by
  obtain ⟨i,hi⟩ := ho
  let e := (h i hi).some
  let p := (Retract.ofIso e.symm).trans (r.retract i)
  have : Simple (x.closedModule (K)) := x.simple_closed (K)
  exact ⟨p.i,fun hz => id_nonzero _ (by rw [← p.retract,hz,Limits.zero_comp])⟩

theorem support (x : W) (hx : r.diff x ≠ 0) (hn : x ≠ closedLabel a) :
    ∃ j : J, x.degree = a.degree + step j := by
  rw [r.diff_eq x (r.off x hn)] at hx
  rcases probeDifference_support (K) a (V) r.label x hx with ho|⟨c,rfl,hc⟩
  · obtain ⟨f,hf⟩ := r.inclusion x (r.off x hn) ho
    obtain ⟨i,hi,_⟩ := Weight.highest_component (K) a (V) x f hf
    rcases adjoint_support hk i with h|⟨j,e⟩
    · exact (hn (Weight.degree_injective (hi.trans
        ((congrArg (a.degree + ·) h).trans (add_zero _))))).elim
    exact ⟨j,hi.trans (congrArg (a.degree + ·) e)⟩
  rw [adjoint_verlinde hk a c (fun h => hn (congrArg closedLabel h))] at hc
  by_contra he
  exact hc (ite_eq_right he)

theorem occurs (c : L) (j : J) (hj : c.degree = a.degree + step j)
    (hz : r.diff (closedLabel c) = 0) : ∃ i, r.label i = closedLabel c := by
  rw [r.diff_eq _ (r.off _ (ne_of_step a _ j hj))] at hz
  exact occurs_of_probeDifference (K) a (V) r.label c (by rw [adjoint_edge hk a c j hj];simp) hz

theorem edge_retract (c : L) (j : J) (hj : c.degree = a.degree + step j)
    (hz : r.diff (closedLabel c) = 0) :
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ (V).integrableModule)) := by
  obtain ⟨i,hi⟩ := r.occurs c j hj hz
  exact r.hit_retract c i hi (fun h => ne_of_step a _ j hj (hi.symm.trans (r.outer_label i h)))

theorem edge_count (x : W) (j : J) (hj : x.degree = a.degree + step j) :
    countLabel r.label x ≤ 1 :=
  (r.count_le x (r.off x (ne_of_step a x j hj))).trans (edge_bound hk a x j hj)

theorem edge_eq (c : L) (j : J) (hj : c.degree = a.degree + step j)
    (ho : ∃ i, r.label i = closedLabel c) :
    r.diff (closedLabel c) = (a.qdim : ℂ) * E₈.probeValue k c.integrableModule 0 -
      E₈.probeValue k a.integrableModule 0 * (c.qdim : ℂ) := by
  have le := r.edge_count (closedLabel c) j hj
  have hp := countLabel_pos _ _ ho
  rw [r.diff_eq _ (r.off _ (ne_of_step a _ j hj)),probeDifference_count,
    adjoint_edge hk a c j hj,show countLabel r.label (closedLabel c) = 1 by omega,
    Nat.cast_one,one_mul,one_mul]

theorem known_wall (x : W) (hx : Known hk x) (hw : E₈.level x.val = k+1) : r.diff x = 0 := by
  have ne (c : L) : closedLabel c ≠ x := by
    rintro rfl
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le c.property)) hw
  rw [r.diff_eq x (r.off x (ne a).symm)]
  simp only [probeDifference,ne,ite_false,Finset.sum_const_zero,mul_zero,sub_zero]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  split
  · rename_i hi
    rw [hi]
    exact hx.2 hw
  rfl

theorem edge_zero (ha : Accurate a) (x : W) (hx : Known hk x) (j : J)
    (hj : x.degree = a.degree + step j) (ho : ∃ i, r.label i = x) : r.diff x = 0 := by
  by_cases hw : E₈.level x.val = k+1
  · exact r.known_wall x hx hw
  let c : L := ⟨x.val,by have := x.property; omega⟩
  change r.diff (closedLabel c) = 0
  rw [r.edge_eq c j hj ho,ha,hx.1 c rfl,sub_self]

theorem missing (ha : Accurate a) (x : W) (hx : Known hk x) (j : J)
    (hj : x.degree = a.degree + step j) (hn : r.diff x ≠ 0) :
    ∃ c : L, x = closedLabel c ∧ r.diff x = -(a.qdim : ℂ) * (c.qdim : ℂ) := by
  have hw : E₈.level x.val ≠ k+1 := fun h => hn (r.known_wall x hx h)
  let c : L := ⟨x.val,by have := x.property; omega⟩
  have no (i : Fin r.n) : r.label i ≠ x := fun h => hn (r.edge_zero ha x hx j hj ⟨i,h⟩)
  refine ⟨c,rfl,?_⟩
  change r.diff (closedLabel c) = _
  rw [r.diff_eq (closedLabel c) (r.off _ (ne_of_step a _ j hj)),probeDifference_interior _ _ _ _ c,
    adjoint_edge hk a c j hj,ha]
  simp only [show ∀ i, r.label i ≠ closedLabel c from no,ite_false,Finset.sum_const_zero,
    mul_zero,one_mul,zero_sub,neg_mul]

theorem edge_nonpos (ha : Accurate a) (x : W) (hx : Known hk x) (j : J)
    (hj : x.degree = a.degree + step j) : RealNonpos (r.diff x) := by
  by_cases hn : r.diff x = 0
  · exact ⟨0,le_rfl,hn.trans Complex.ofReal_zero.symm⟩
  obtain ⟨c,_,hc⟩ := r.missing ha x hx j hj hn
  exact ⟨-a.qdim * c.qdim,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.qdim_pos.le)
    c.qdim_pos.le,by rw [hc,Complex.ofReal_mul,Complex.ofReal_neg]⟩

end Row

end CatLib.WZW.TypeE8
