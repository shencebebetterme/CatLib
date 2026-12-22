/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:14:55 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Leaf
public import CatLib.FusionCategory.Braid.Tower.Even

/-! # Occurrence at each depth of the orthogonal vector tower -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "o" => fusionUnitClass (C:=C) ℂ
variable {n m : ℕ} {x i j k z : SimpleClass C} {a b c d : YoungDiagram}

abbrev Label (n : ℕ) := {a : YoungDiagram // Short n a}

/-- Labelings may depend on the parity of the tensor power. -/
structure Graph (n : ℕ) (x : SimpleClass C) where
  rank : 2 ≤ n
  shape : ℕ → SimpleClass C ≃ Label n
  even : ∀ d, shape (2*d) = shape 0
  unit : (shape 0 (o)).val = ⊥
  edge : ∀ m j i, Edge x.rep j i ↔ ∃ u, Move n (shape m j).val (shape (m+1) i).val u
  returns : Edge x.rep x (o)
  mult : ∀ j i : SimpleClass C, fusionMultiplicity ℂ j.rep x.rep i.rep ≤ 1

namespace Graph

theorem zero : Occurs (tower x.rep 0) i ↔ i = (o) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  rw [occurs_iff,tower,finrank_hom_simple_simple ℂ,← SimpleClass.of_eq_iff,SimpleClass.of_rep]
  change 0 < (if i = (o) then (1:ℕ) else 0) ↔ _
  split <;> simp_all

theorem step : Occurs (tower x.rep (m+1)) i ↔
    ∃ j, Occurs (tower x.rep m) j ∧ Edge x.rep j i := by
  let := SimpleClass.fintype ℂ C
  rw [occurs_iff]
  change 0 < Module.finrank ℂ (i.rep ⟶ (tensorRight x.rep).obj (tower x.rep m)) ↔ _
  rw [hom_finrank_map_eq_sum_simples]
  simp_rw [Edge,occurs_iff]
  rw [Nat.pos_iff_ne_zero,Ne,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ,forall_const,mul_eq_zero,Nat.pos_iff_ne_zero]
  push Not
  rfl

variable (g : Graph n x)
include g

theorem unit_even (d : ℕ) : Occurs (tower x.rep (2*d)) (o) := by
  induction d with
  | zero => exact zero.mpr rfl
  | succ d ih =>
    rw [Nat.mul_succ]
    have e := (fusionUnitClassRepIso ℂ (C:=C) ⊗ᵢ Iso.refl x.rep) ≪≫ (λ_ x.rep)
    exact step.mpr ⟨x,step.mpr ⟨_,ih,⟨e.symm.retract⟩⟩,g.returns⟩

theorem occurs (h : Lift n m (g.shape m i).val a) :
    Occurs (tower x.rep m) i ↔ a.card ≤ m := by
  induction m generalizing i a with
  | zero =>
    rw [zero]
    constructor
    · rintro rfl
      rcases h.side with e|e
      · rw [← e,g.unit]; exact le_rfl
      have t := e.parity
      rw [g.unit,show (⊥ : YoungDiagram).card = 0 from rfl] at t
      exact False.elim (t h.parity.symm)
    intro e
    have b : a = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e))
    have f : Lift n 0 (g.shape 0 (o)).val a :=
      ⟨(g.shape 0 (o)).property,.inl (g.unit.trans b.symm),h.parity⟩
    exact (g.shape 0).injective (Subtype.ext (h.label f))
  | succ m ih =>
    constructor
    · intro hi
      obtain ⟨j,hj,e⟩ := step.mp hi
      obtain ⟨b,q⟩ := (g.shape m j).property.lift m
      have := (ih q).mp hj
      obtain ⟨u,p⟩ := (g.edge m j i).mp e
      rcases q.across h (by omega) p with ⟨y,t,_⟩|⟨y,t,_⟩ <;> have := t.card <;> omega
    intro e
    have parity := h.parity
    by_cases f : 0 < a.card
    · obtain ⟨c,d,y,v,r⟩ := h.previous g.rank f
      let j := (g.shape m).symm ⟨c,v.base⟩
      have s : (g.shape m j).val = c := by simp [j]
      have w : Lift n m (g.shape m j).val d := by
        rw [s]
        have := r.card
        exact ⟨v.base,v.side,by omega⟩
      have u := w.move h (u:=content n y) (.inl ⟨y,r,rfl⟩)
      exact step.mpr ⟨j,(ih w).mpr (by have := r.card; omega),(g.edge m j i).mpr ⟨_,u⟩⟩
    have b : a = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp (by change a.card = 0; omega))
    obtain ⟨d,ed⟩ : ∃ d, m+1 = 2*d := ⟨(m+1)/2,by omega⟩
    have u : (g.shape (m+1) (o)).val = a := by rw [ed,g.even,g.unit,b]
    have v : Lift n (m+1) (g.shape (m+1) (o)).val a :=
      ⟨(g.shape _ _).property,.inl u,parity⟩
    have eq : i = (o) := (g.shape (m+1)).injective (Subtype.ext (h.label v))
    rw [eq,ed]
    exact g.unit_even d

theorem covers : ∃ m, ∀ d : ℕ, m < d → Covers (tower x.rep (2*d)) := by
  let := SimpleClass.fintype ℂ C
  choose a h using fun i => (g.shape 0 i).property.lift 0
  refine ⟨Finset.univ.sup (fun i => (a i).card),?_⟩
  intro d e i
  have b := Finset.le_sup (f:=fun i => (a i).card) (Finset.mem_univ i)
  have v : Lift n (2*d) (g.shape (2*d) i).val (a i) := by
    rw [g.even]
    exact ⟨(h i).base,(h i).side,by have := (h i).parity; omega⟩
  apply (g.occurs v).mpr
  exact le_trans b (by omega)

end Graph
end CatLib.WZW.OrthogonalDiagram
