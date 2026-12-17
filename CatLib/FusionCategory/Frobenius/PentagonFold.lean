/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 09:03:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonChords
public import CatLib.FusionCategory.Frobenius.AffineFactors

/-! # A missing twist in the affine pentagon forces a four-point pattern -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pentagon.Diagram
open External AffineImage groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type} [Group G] (p : Diagram G)

def Generates : Prop :=
  ∀ H : Subgroup G, p.a ∈ H → p.b ∈ H → p.c ∈ H → p.d ∈ H → p.e ∈ H → ⊤ ≤ H

theorem Generates.rotate (h : p.Generates) : p.rot.Generates :=
  fun H a b c d e => h H e a b c d

theorem fold_first (gen : p.Generates) (ha : p.a = 1)
    (center : ∀ z : G, (∀ g, Commute g z) → z = 1)
    (test : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → (∀ m ∈ M, Commute p.e m) → p.e = 1) :
    (p.b = 1 ∧ p.c = p.e) ∨ (p.e = 1 ∧ p.d = p.b) := by
  let P := p.d*p.b⁻¹
  let Q := p.c*p.e⁻¹
  have comm : Commute P Q := by simpa [P,Q,ha] using p.rel
  have bP : Commute p.b P := p.bd.mul_right (Commute.refl _).inv_right
  have eQ : Commute p.e Q := p.ce.symm.mul_right (Commute.refl _).inv_right
  let M := Subgroup.centralizer ({p.e,P} : Set G)
  have bm : p.b ∈ M := by
    rintro _ (rfl|h)
    · exact p.eb.eq
    rw [Set.mem_singleton_iff] at h
    rw [h,bP.eq]
  have qm : Q ∈ M := by
    rintro _ (rfl|h)
    · exact eQ.eq
    rw [Set.mem_singleton_iff] at h
    rw [h,comm.eq]
  by_cases bot : M = ⊥
  · rw [bot] at bm qm
    exact .inl ⟨bm,mul_inv_eq_one.mp qm⟩
  have norm : M.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    let H := Subgroup.normalizer (M : Set G)
    have both (x : G) (h : x ∈ ({p.e,P} : Set G)) : x ∈ H :=
      Subgroup.centralizer_le_normalizer _ (Set.subset_centralizer_centralizer h)
    have e := both p.e (by simp)
    have b := M.le_normalizer bm
    have c := H.mul_mem (M.le_normalizer qm) e
    have d := H.mul_mem (both P (by simp)) b
    unfold Q at c
    unfold P at d
    rw [inv_mul_cancel_right] at c d
    exact top_unique (gen H (ha.symm ▸ H.one_mem) b c d e)
  have e := test M norm bot fun m h => h p.e (by simp)
  right
  refine ⟨e,mul_inv_eq_one.mp (center P ?_)⟩
  have cp : Commute P p.c := by simpa [Q,e] using comm
  have dp : Commute P p.d := (Commute.refl _).mul_left p.bd.inv_left
  have l := gen (Subgroup.centralizer {P})
    (by rw [ha]; exact Subgroup.one_mem _)
    (Subgroup.mem_centralizer_singleton_iff.mpr bP.eq)
    (Subgroup.mem_centralizer_singleton_iff.mpr cp.symm.eq)
    (Subgroup.mem_centralizer_singleton_iff.mpr dp.symm.eq)
    (by rw [e]; exact Subgroup.one_mem _)
  exact fun g => Subgroup.mem_centralizer_singleton_iff.mp (l (Subgroup.mem_top g))

def Sensitive (x : G) : Prop :=
  ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → (∀ m ∈ M, Commute x m) → x = 1

def Folded : Prop :=
  (p.a = 1 ∧ p.b = 1 ∧ p.c = p.e) ∨
  (p.b = 1 ∧ p.c = 1 ∧ p.d = p.a) ∨
  (p.c = 1 ∧ p.d = 1 ∧ p.e = p.b) ∨
  (p.d = 1 ∧ p.e = 1 ∧ p.a = p.c) ∨
  (p.e = 1 ∧ p.a = 1 ∧ p.b = p.d)

theorem fold (gen : p.Generates) (center : ∀ z : G, (∀ g, Commute g z) → z = 1)
    (a : Sensitive p.a) (b : Sensitive p.b) (c : Sensitive p.c)
    (d : Sensitive p.d) (e : Sensitive p.e)
    (miss : p.a = 1 ∨ p.b = 1 ∨ p.c = 1 ∨ p.d = 1 ∨ p.e = 1) : p.Folded := by
  have u := Generates.rotate p gen
  have v := Generates.rotate p.rot u
  have w := Generates.rotate p.rot.rot v
  have z := Generates.rotate p.rot.rot.rot w
  unfold Folded
  rcases miss with h|h|h|h|h
  · have := p.fold_first gen h center e
    grind
  · have := p.rot.fold_first u h center a
    simp only [rot] at this
    grind
  · have := p.rot.rot.fold_first v h center b
    simp only [rot] at this
    grind
  · have := p.rot.rot.rot.fold_first w h center c
    simp only [rot] at this
    grind
  have := p.rot.rot.rot.rot.fold_first z h center d
  simp only [rot] at this
  grind

end CatLib.Frobenius.Pentagon.Diagram
