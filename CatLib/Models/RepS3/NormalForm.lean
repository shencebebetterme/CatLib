/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:50:38 +08:00
-/
module

public import CatLib.Models.RepS3.Gauge

/-! # Solving the pentagon in a fixed gauge

Twenty-one instances suffice. In particular the unit and sign outputs
of the four-plane pentagon force the minus sign on the mixed triples
and the entry 1/2 on the two invertible intermediate labels.
-/

@[expose] public section
namespace CatLib.RepS3.Symbols
open FSymbol FusionMat
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev Cell := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3

private def cells : List Cell :=
  [(1,1,1,1,0,0), (1,1,2,2,0,2), (1,2,1,2,2,2), (1,2,2,0,2,1),
   (1,2,2,1,2,0), (1,2,2,2,2,2), (2,1,1,2,2,0), (2,1,2,0,2,2),
   (2,1,2,1,2,2), (2,1,2,2,2,2), (2,2,1,0,1,2), (2,2,1,1,0,2),
   (2,2,1,2,2,2), (2,2,2,0,2,2), (2,2,2,1,2,2),
   (2,2,2,2,0,0), (2,2,2,2,0,1), (2,2,2,2,0,2), (2,2,2,2,1,0),
   (2,2,2,2,1,1), (2,2,2,2,1,2), (2,2,2,2,2,0), (2,2,2,2,2,1),
   (2,2,2,2,2,2)]

private def entry (F : Table) (p : Cell) : ℂ :=
  F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

private theorem cells_complete : ∀ a b c d x y, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    N a b x → N x c d → N b c y → N a y d → (a,b,c,d,x,y) ∈ cells := by decide +kernel

private theorem ext_cells {F G F' G' : Table}
    (h : Coherent N F G 0) (h' : Coherent N F' G' 0)
    (eqn : ∀ p ∈ cells, entry F p = entry F' p) : F = F' := by
  funext a b c d x y
  by_cases v : N a b x ∧ N x c d ∧ N b c y ∧ N a y d
  · obtain ⟨i,j,k,l⟩ := v
    by_cases ha : a = 0
    · subst a
      obtain rfl := (unit_left _ _).mp i
      obtain rfl := (unit_left _ _).mp l
      exact (h.2.2.2.1.left_unit h.2.1 h.1 h.2.2.1 unit_left k).trans
        (h'.2.2.2.1.left_unit h'.2.1 h'.1 h'.2.2.1 unit_left k).symm
    by_cases hb : b = 0
    · subst b
      obtain rfl := (unit_right _ _).mp i
      obtain rfl := (unit_left _ _).mp k
      exact (h.2.2.2.1 _ _ _ j).trans (h'.2.2.2.1 _ _ _ j).symm
    by_cases hc : c = 0
    · subst c
      obtain rfl := (unit_right _ _).mp k
      obtain rfl := (unit_right _ _).mp j
      exact (h.2.2.2.1.right_unit h.2.1 h.1 h.2.2.1 unit_right i).trans
        (h'.2.2.2.1.right_unit h'.2.1 h'.1 h'.2.2.1 unit_right i).symm
    exact eqn _ (cells_complete a b c d x y ha hb hc i j k l)
  · exact (h.1.eq_zero v).trans (h'.1.eq_zero v).symm

variable {F G : Table}

/-- Once four vertex coefficients have been fixed, the three-plane scalar
is a cube root, and determines all associator entries. -/
theorem determined (h : Coherent N F G 0) (v : Fixed F) :
    phase F ^ 3 = 1 ∧ F = symbol (phase F) := by

  have l : ∀ {t u y}, N t u y → F 0 t u y t y = 1 :=
    h.2.2.2.1.left_unit h.2.1 h.1 h.2.2.1 unit_left
  have r : ∀ {s t x}, N s t x → F s t 0 x x t = 1 :=
    h.2.2.2.1.right_unit h.2.1 h.1 h.2.2.1 unit_right
  have m : ∀ a b c, N a b c → F a 0 b c a b = 1 := h.2.2.2.1
  have pA := h.2.1 1 1 1 2 2 0 1 2 2
  have pC := h.2.1 1 2 1 2 2 2 2 2 2
  have pD := h.2.1 1 1 2 2 0 0 2 0 1
  have pG := h.2.1 2 1 1 2 0 2 2 2 2
  have pI := h.2.1 1 2 1 2 1 2 2 2 0
  have pF := h.2.1 1 1 2 2 2 0 2 2 2
  have pJ := h.2.1 2 1 2 2 0 2 2 2 2
  have pM := h.2.1 2 2 1 2 0 2 2 2 2
  have pO := h.2.1 1 2 2 2 1 2 2 2 0
  have pa := h.2.1 2 2 2 2 2 0 2 2 0
  have pb := h.2.1 2 1 2 2 2 2 0 0 1
  have pd := h.2.1 1 2 2 2 2 2 1 0 2
  have pe := h.2.1 1 2 2 2 2 2 1 1 2
  have pf := h.2.1 1 2 2 2 2 2 0 2 2
  have pg := h.2.1 2 1 2 2 2 2 2 0 1
  have pi := h.2.1 1 2 2 2 2 2 2 2 2
  have pK := h.2.1 2 2 1 2 2 1 0 2 0
  have pL := h.2.1 2 2 1 2 2 0 1 2 0
  have pU := h.2.1 2 2 2 2 0 0 2 0 2
  have pV := h.2.1 2 2 2 2 1 0 2 0 2
  have pZ := h.2.1 2 2 2 2 2 2 0 2 0
  simp (disch := decide +kernel) only [Fin.sum_univ_three, h.1.eq_zero, l, r, m,
    v.sign_sign, v.sign_plane, v.middle, v.corner,
    zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one] at pA pC pD pG pI pF pJ pM pO pa pb pd pe pf pg pi pK pL pU pV pZ
  have nz := phase_ne h
  have jf : F 2 1 2 2 2 2 * F 1 2 2 2 2 2 = 1 := by
    apply mul_right_cancel₀ nz
    linear_combination -pJ
  have C : F 1 2 1 2 2 2 = 1 := by
    linear_combination -pC + (1 - F 1 2 1 2 2 2) * jf
  rw [C] at pI
  rw [pI, mul_one, pO] at pV
  have diff : 1 = (1 - F 1 2 2 2 2 2) * F 2 2 2 2 0 0 := by
    linear_combination pU - pV - (1 - F 1 2 2 2 2 2) * pa
  have minus : F 1 2 2 2 2 2 = -1 := by
    linear_combination (F 1 2 2 2 2 2 + 1) * diff + F 2 2 2 2 0 0 * pF
  rw [minus] at diff jf pO pi pf
  have half : F 2 2 2 2 0 0 = 1/2 := by linear_combination -diff / 2
  have J : F 2 1 2 2 2 2 = -1 := by linear_combination -jf
  have M : F 2 2 1 2 2 2 = -1 := by
    rw [J] at pM
    apply mul_right_cancel₀ nz
    linear_combination pM
  have g : F 2 2 2 2 2 0 = F 2 2 2 0 2 2 / 2 := by
    rw [half] at pZ
    apply mul_left_cancel₀ nz
    linear_combination pZ
  rw [half, g] at pa
  have root : F 2 2 2 0 2 2 ^ 3 = 1 := by linear_combination -2 * pa
  have K : F 2 2 1 0 1 2 = 1 := by
    rw [pd,half] at pK
    linear_combination -2 * pK
  have L : F 2 2 1 1 0 2 = 1 := by
    rw [pd,half] at pL
    linear_combination -2 * pL
  have diag : F 2 2 2 2 2 2 = 0 := by linear_combination -pi / 2
  rw [C, mul_one, ← pb] at pe
  rw [← pD, one_mul] at pf
  rw [g, J] at pg
  have last : F 2 2 2 2 2 1 = - (F 2 2 2 0 2 2 / 2) := by linear_combination pg
  refine ⟨root,ext_cells h (coherent root) ?_⟩
  simp only [cells, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const,
    and_true, entry, ← pA, v.sign_sign, C, ← pD, v.sign_plane, minus, ← pG, v.middle,
    pI, J, K, L, M, pO, ← pb, v.corner, pd, pe, ← pf, g, last, diag, half]
  norm_num [phase, symbol, numerator, Orthogonal.paths, Orthogonal.allows, plane, Term.eval]
  constructor <;> ring

/-- Complete unital gauge classification of the numerical pentagon. -/
theorem normalForm (h : Coherent N F G 0) :
    phase F ^ 3 = 1 ∧ ∃ g : Gauge, UnitalGauge 0 g ∧ FSymbol.gauge g F = symbol (phase F) := by
  obtain ⟨g,u,v⟩ := fix h
  obtain ⟨root,e⟩ := determined (rescale h u) v
  rw [phase_gauge] at root e
  exact ⟨root,g,u,e⟩

theorem gauge_iff {z w : ℂ} :
    (∃ g : Gauge, FSymbol.gauge g (symbol z) = symbol w) ↔ z = w := by
  constructor
  · rintro ⟨g,e⟩
    have h := phase_gauge (symbol z) g
    rw [e] at h
    simpa only [phase,symbol_phase] using h.symm
  · rintro rfl
    exact ⟨1,by funext a b c t x y; simp [FSymbol.gauge]⟩

end CatLib.RepS3.Symbols
