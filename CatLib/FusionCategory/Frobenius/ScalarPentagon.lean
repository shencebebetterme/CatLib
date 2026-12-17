/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:46:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimplePentagon
public import CatLib.FusionCategory.Frobenius.PentagonDiagram

/-! # The two remaining factors when a pentagon entry is scalar -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module Pentagon
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V

theorem Scalar.keeps {a : M} (h : Scalar a) (L : Submodule ℂ V) : Keeps a L := by
  obtain ⟨z,rfl⟩ := h
  exact fun _ h => L.smul_mem _ h

theorem Keeps.mul {a b : M} {L : Submodule ℂ V} (h : Keeps a L) (k : Keeps b L) :
    Keeps (a*b) L := fun _ hv => h _ (k _ hv)

theorem Scalar.central {a : Mˣ} (h : Scalar a.val) (b : Mˣ) : Commute a b := by
  obtain ⟨z,e⟩ := h
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,e]
  exact ((Commute.one_left _).smul_left z).eq

variable [FiniteDimensional ℂ V]

private theorem scalar_pair {A B C D : M} (dim : finrank ℂ V = 3)
    (ac : Commute A C) (ad : Commute A D) (bc : Commute B C) (bd : Commute B D)
    (simple : ∀ L, Keeps A L → Keeps B L → Keeps C L → Keeps D L → L = ⊥ ∨ L = ⊤)
    (ns : ¬ Scalar A) : Scalar C ∧ Scalar D := by
  obtain ⟨L,line,k⟩ := common_line dim ns
  obtain ⟨x,hx⟩ := stable_line line (k C ac.symm)
  obtain ⟨y,hy⟩ := stable_line line (k D ad.symm)
  let W := C.eigenspace x ⊓ D.eigenspace y
  have sub : L ≤ W := le_inf hx hy
  have ne : W ≠ ⊥ := fun e => by rw [bot_unique (sub.trans e.le),finrank_bot] at line; omega
  have a : Keeps A W := fun v h => ⟨keeps_eigen ac x v h.1,keeps_eigen ad y v h.2⟩
  have b : Keeps B W := fun v h => ⟨keeps_eigen bc x v h.1,keeps_eigen bd y v h.2⟩
  have c (v) (h : v ∈ W) : C v = x • v := End.mem_eigenspace_iff.mp h.1
  have d (v) (h : v ∈ W) : D v = y • v := End.mem_eigenspace_iff.mp h.2
  have top := (simple W a b (fun v h => by rw [c v h]; exact W.smul_mem _ h)
    (fun v h => by rw [d v h]; exact W.smul_mem _ h)).resolve_left ne
  exact ⟨⟨x,LinearMap.ext fun v => c v (by rw [top]; trivial)⟩,
    ⟨y,LinearMap.ext fun v => d v (by rw [top]; trivial)⟩⟩

theorem separate_pairs {A B C D : M} (dim : finrank ℂ V = 3)
    (ac : Commute A C) (ad : Commute A D) (bc : Commute B C) (bd : Commute B D)
    (simple : ∀ L, Keeps A L → Keeps B L → Keeps C L → Keeps D L → L = ⊥ ∨ L = ⊤) :
    Scalar A ∧ Scalar B ∨ Scalar C ∧ Scalar D := by
  by_cases a : Scalar A
  · by_cases b : Scalar B
    · exact .inl ⟨a,b⟩
    exact .inr (scalar_pair dim bc bd ac ad (fun L x y => simple L y x) b)
  exact .inr (scalar_pair dim ac ad bc bd simple a)

theorem split_diagram (p : Diagram Mˣ)
    (h : SimpleFive p.a.val p.b.val p.c.val p.d.val p.e.val) (dim : finrank ℂ V = 3)
    (sa : Scalar p.a.val) :
    Scalar p.b.val ∧ Scalar (p.c*p.e⁻¹).val ∨ Scalar p.e.val ∧ Scalar (p.d*p.b⁻¹).val := by
  let P := p.d*p.b⁻¹
  let Q := p.c*p.e⁻¹
  have pq : Commute P Q := by
    have t : Commute P (Q*p.a⁻¹) := by simpa [P,Q] using p.rel.mul_left (sa.central _)
    simpa using t.mul_right (sa.central _).symm
  have bp : Commute p.b P := p.bd.mul_right (Commute.refl _).inv_right
  have eq : Commute p.e Q := p.ce.symm.mul_right (Commute.refl _).inv_right
  apply separate_pairs dim h.eb.symm (congrArg Units.val bp.eq)
    (congrArg Units.val eq.symm.eq) (congrArg Units.val pq.symm.eq)
  intro L b q e t
  have c := q.mul e
  have d := t.mul b
  unfold Q at c
  unfold P at d
  rw [← Units.val_mul,inv_mul_cancel_right] at c d
  exact h.simple _ (sa.keeps L) b c d e

end CatLib.Frobenius.RankOneUpdate
