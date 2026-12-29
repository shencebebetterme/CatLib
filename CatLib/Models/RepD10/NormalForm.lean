/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:19:34 +08:00
-/
module

public import CatLib.Models.RepD10.Initial
public import CatLib.Models.RepD10.Pentagon
import Mathlib.Tactic.LinearCombination

/-! # Solving the pentagons of the dihedral representation rule

After fixing the sign and the vacuum entries, the remaining equations
are triangular. The first group fixes all entries independent of the
phase. The second propagates the phase along the doublet channels.
Finally the pentagon on two signs and two doublets gives its fifth power.
-/

@[expose] public section
namespace CatLib.RepD10.Symbols
open FSymbol FusionMat
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096

private abbrev Cell := Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- Nonunit admissible channels, in lexicographic order. -/
private def cells : List Cell :=
  [(1,1,1,1,0,0), (1,1,2,2,0,2), (1,1,3,3,0,3), (1,2,1,2,2,2), (1,2,2,0,2,1),
   (1,2,2,1,2,0), (1,2,2,3,2,3), (1,2,3,2,2,2), (1,2,3,3,2,3), (1,3,1,3,3,3),
   (1,3,2,2,3,2), (1,3,2,3,3,3), (1,3,3,0,3,1), (1,3,3,1,3,0), (1,3,3,2,3,2),
   (2,1,1,2,2,0), (2,1,2,0,2,2), (2,1,2,1,2,2), (2,1,2,3,2,2), (2,1,3,2,2,3),
   (2,1,3,3,2,3), (2,2,1,0,1,2), (2,2,1,1,0,2), (2,2,1,3,3,2), (2,2,2,2,0,0),
   (2,2,2,2,0,1), (2,2,2,2,0,3), (2,2,2,2,1,0), (2,2,2,2,1,1), (2,2,2,2,1,3),
   (2,2,2,2,3,0), (2,2,2,2,3,1), (2,2,2,2,3,3), (2,2,2,3,3,3), (2,2,3,0,3,2),
   (2,2,3,1,3,2), (2,2,3,2,3,3), (2,2,3,3,0,2), (2,2,3,3,0,3), (2,2,3,3,1,2),
   (2,2,3,3,1,3), (2,3,1,2,2,3), (2,3,1,3,3,3), (2,3,2,0,2,2), (2,3,2,1,2,2),
   (2,3,2,2,3,3), (2,3,2,3,2,2), (2,3,2,3,2,3), (2,3,2,3,3,2), (2,3,2,3,3,3),
   (2,3,3,0,3,2), (2,3,3,1,3,2), (2,3,3,2,2,0), (2,3,3,2,2,1), (2,3,3,2,3,0),
   (2,3,3,2,3,1), (2,3,3,3,2,2), (3,1,1,3,3,0), (3,1,2,2,3,2), (3,1,2,3,3,2),
   (3,1,3,0,3,3), (3,1,3,1,3,3), (3,1,3,2,3,3), (3,2,1,2,2,2), (3,2,1,3,3,2),
   (3,2,2,0,2,3), (3,2,2,1,2,3), (3,2,2,2,3,3), (3,2,2,3,2,0), (3,2,2,3,2,1),
   (3,2,2,3,3,0), (3,2,2,3,3,1), (3,2,3,0,3,3), (3,2,3,1,3,3), (3,2,3,2,2,2),
   (3,2,3,2,2,3), (3,2,3,2,3,2), (3,2,3,2,3,3), (3,2,3,3,2,2), (3,3,1,0,1,3),
   (3,3,1,1,0,3), (3,3,1,2,2,3), (3,3,2,0,2,3), (3,3,2,1,2,3), (3,3,2,2,0,2),
   (3,3,2,2,0,3), (3,3,2,2,1,2), (3,3,2,2,1,3), (3,3,2,3,2,2), (3,3,3,2,2,2),
   (3,3,3,3,0,0), (3,3,3,3,0,1), (3,3,3,3,0,2), (3,3,3,3,1,0), (3,3,3,3,1,1),
   (3,3,3,3,1,2), (3,3,3,3,2,0), (3,3,3,3,2,1), (3,3,3,3,2,2)]

private theorem complete : ∀ a, a ≠ 0 → ∀ b, b ≠ 0 → ∀ c, c ≠ 0 →
    ∀ d x y, N a b x → N x c d → N b c y → N a y d → (a,b,c,d,x,y) ∈ cells :=
  by decide +kernel

/-- Read a term in the arithmetic form used in the scalar equations. -/
private noncomputable def read (z : ℂ) (t : Term) : ℂ :=
  let w := if t.p = 0 then 1 else if t.p = 1 then z else z ^ t.p.val
  if t.n = 0 then 0 else if t.n = 2 then w else if t.n = -2 then -w
  else if t.n = 1 then w / 2 else if t.n = -1 then -w / 2 else RootTerm.eval z t / 2

private theorem read_eq (z : ℂ) (t : Term) : read z t = RootTerm.eval z t / 2 := by
  have pow : (if t.p = 0 then 1 else if t.p = 1 then z else z ^ t.p.val) = z ^ t.p.val := by
    split
    · rename_i e; rw [e]; simp
    split
    · rename_i e; rw [e]; simp
    rfl
  simp only [read, pow, RootTerm.eval]
  split_ifs with a b c d e <;> first | rfl | norm_num [*]
  ring

private def agrees (F : Table) (z : ℂ) (p : Cell) : Prop :=
  let (a,b,c,d,x,y) := p
  F a b c d x y = read z (numerator a b c d x y)

private theorem ext_cells {F G : Table} (h : Coherent N F G 0) {z : ℂ} (hz : z ^ 5 = 1)
    (eqn : ∀ p ∈ cells, agrees F z p) : F = symbol z := by
  apply h.eq_of_nonunit (coherent hz)
  intro a b c d x y ha hb hc i j k l
  exact (eqn _ (complete a ha b hb c hc d x y i j k l)).trans (read_eq _ _)

/-- In the chosen gauge all entries are determined by one fifth root. -/
theorem determined {F G : Table} (h : Coherent N F G 0) (v : Fixed F) :
    phase F ^ 5 = 1 ∧ F = symbol (phase F) := by
  have u := initial h v
  let z := phase F
  have a73 : F 3 2 3 1 3 3 = -z := by simp [z, phase, v.f222333]
  have nz : z ≠ 0 := by
    have t : F 3 2 3 1 3 3 ≠ 0 := h.2.2.1.ne_zero h.1 (by decide) (by decide) (by decide)
    simpa only [a73, neg_ne_zero] using t
  have l : ∀ {t w y}, N t w y → F 0 t w y t y = 1 :=
    h.2.2.2.1.left_unit h.2.1 h.1 h.2.2.1 unit_left
  have r : ∀ {s t x}, N s t x → F s t 0 x x t = 1 :=
    h.2.2.2.1.right_unit h.2.1 h.1 h.2.2.1 unit_right
  have m : ∀ a b c, N a b c → F a 0 b c a b = 1 := h.2.2.2.1
  have p77 := h.2.1 2 2 2 3 2 3 3 3 3
  have p98 := h.2.1 2 2 3 3 3 3 2 2 3
  have p46 := h.2.1 2 3 3 2 3 2 3 2 2
  have p74 := h.2.1 3 2 2 3 2 2 3 3 2
  have p52 := h.2.1 2 2 2 3 2 0 2 2 0
  have p90 := h.2.1 2 2 3 3 3 3 0 0 2
  have p91 := h.2.1 3 3 3 1 3 0 3 3 1
  have p56 := h.2.1 2 2 2 3 3 0 2 3 2
  have p3 := h.2.1 1 2 1 2 3 2 2 2 3
  have p7 := h.2.1 1 2 3 3 3 2 2 2 3
  have p14 := h.2.1 1 2 2 3 2 2 3 3 2
  have p9 := h.2.1 1 3 1 2 2 3 3 2 2
  have p16 := h.2.1 2 1 2 2 2 2 0 3 3
  have p20 := h.2.1 2 1 2 2 3 2 3 3 3
  have p41 := h.2.1 2 3 1 2 1 2 2 2 2
  have p53 := h.2.1 2 3 3 1 2 2 2 3 1
  have p23 := h.2.1 2 2 2 1 2 0 2 2 3
  have p59 := h.2.1 2 2 1 2 3 3 3 2 3
  have p60 := h.2.1 2 2 1 3 0 3 3 3 2
  have p93 := h.2.1 3 3 1 3 3 0 1 3 0
  have p94 := h.2.1 3 3 3 1 3 1 3 3 1
  have p61 := h.2.1 1 3 1 3 0 3 3 3 1
  have p62 := h.2.1 2 2 1 3 2 3 3 3 3
  have p42 := h.2.1 2 3 1 2 3 3 3 2 2
  have p64 := h.2.1 2 2 2 1 3 3 3 2 3
  have p81 := h.2.1 2 2 3 1 2 3 2 3 3
  have p63 := h.2.1 2 3 2 1 3 3 3 2 2
  have p13 := h.2.1 1 3 3 3 3 3 1 0 3
  have p2 := h.2.1 1 1 3 3 0 0 3 0 1
  have p0 := h.2.1 1 1 1 3 3 0 1 3 3
  have p1 := h.2.1 1 1 2 2 3 0 2 3 3
  have p79 := h.2.1 1 3 3 1 0 3 1 3 1
  have p57 := h.2.1 3 3 1 1 0 0 1 0 3
  have p15 := h.2.1 2 1 1 2 0 2 2 2 2
  have p72 := h.2.1 1 3 2 3 0 3 3 3 1
  have p50 := h.2.1 2 2 2 3 0 3 3 3 2
  have p75 := h.2.1 2 3 2 3 0 3 3 3 2
  have p66 := h.2.1 3 2 3 2 1 2 2 2 3
  have p67 := h.2.1 3 2 2 2 1 3 2 3 3
  have p45 := h.2.1 2 2 2 2 2 3 3 3 3
  have p31 := h.2.1 2 3 3 2 2 2 3 3 1
  have p25 := h.2.1 2 2 3 2 2 0 3 2 1
  have p84 := h.2.1 2 2 3 2 2 3 0 2 1
  have p86 := h.2.1 1 3 3 2 2 3 1 2 2
  have p65 := h.2.1 3 2 2 2 2 2 0 1 2
  have p68 := h.2.1 3 3 2 2 3 0 2 3 0
  have p30 := h.2.1 3 2 2 2 2 2 0 0 2
  have p70 := h.2.1 2 2 2 2 3 3 3 0 2
  have p43 := h.2.1 2 2 3 2 2 0 3 2 0
  have p89 := h.2.1 2 3 3 3 0 2 3 2 2
  have p78 := h.2.1 3 2 3 2 3 2 3 2 0
  have p27 := h.2.1 3 2 2 2 2 2 1 0 2
  have p85 := h.2.1 3 3 2 3 2 0 2 2 3
  have p87 := h.2.1 1 3 3 2 2 3 1 3 2
  have p5 := h.2.1 1 3 2 2 1 3 2 3 0
  have p28 := h.2.1 2 1 2 2 2 2 1 0 1
  have p29 := h.2.1 1 2 2 2 2 2 1 3 2
  have p39 := h.2.1 1 2 2 3 3 2 1 2 3
  have p21 := h.2.1 2 2 1 2 2 1 0 2 3
  have p47 := h.2.1 2 2 3 2 2 3 0 3 3
  have p38 := h.2.1 2 2 2 2 3 0 2 3 3
  have p88 := h.2.1 2 2 3 2 3 3 2 2 3
  have p92 := h.2.1 2 2 3 3 3 3 0 2 3
  have p95 := h.2.1 1 3 3 3 3 3 1 2 3
  have p96 := h.2.1 3 3 2 2 3 2 3 3 0
  have p54 := h.2.1 2 2 3 3 3 3 2 0 2
  have p55 := h.2.1 2 1 3 3 2 2 3 0 1
  have p97 := h.2.1 3 1 3 3 3 3 2 0 1
  have p76 := h.2.1 3 2 3 3 2 2 3 0 2
  have p71 := h.2.1 2 2 2 2 3 3 3 1 2
  have p69 := h.2.1 2 3 2 2 2 2 0 1 3
  have p82 := h.2.1 2 2 3 2 0 3 2 3 2
  have p4 := h.2.1 1 3 3 2 0 3 2 3 1
  have p35 := h.2.1 1 2 2 3 0 2 3 2 1
  have p22 := h.2.1 2 2 3 1 1 3 0 3 2
  have p40 := h.2.1 1 2 2 3 3 2 1 3 3
  have p51 := h.2.1 1 2 3 3 0 2 3 2 1
  have root := h.2.1 1 1 2 2 0 0 2 0 1
  simp (disch := decide +kernel) only [Fin.sum_univ_four, h.1.eq_zero, l, r, m,
    v.f122323, v.f133031, v.f213223, v.f222333, v.f223032, v.f223233,
    v.f223302, v.f232122, v.f232332, v.f312232, v.f331103, v.f332123,
    mul_zero, zero_mul, zero_add, add_zero, one_mul, mul_one]
    at p77 p98 p46 p74 p52 p90 p91 p56 p3 p7 p14 p9 p16 p20 p41 p53 p23 p59
      p60 p93 p94 p61 p62 p42 p64 p81 p63 p13 p2 p0 p1 p79 p57 p15 p72 p50
      p75 p66 p67 p45 p31 p25 p84 p86 p65 p68 p30 p70 p43 p89 p78 p27 p85 p87
      p5 p28 p29 p39 p21 p47 p38 p88 p92 p95 p96 p54 p55 p97 p76 p71 p69 p82
      p4 p35 p22 p40 p51 root
  -- Vanishing entries and scalars independent of z.
  have a77 : F 3 2 3 2 3 3 = 0 := by linear_combination p77
  have a98 : F 3 3 3 3 2 2 = 0 := by linear_combination p98
  have a46 : F 2 3 2 3 2 2 = 0 := by linear_combination p46
  have a74 : F 3 2 3 2 2 2 = 0 := by linear_combination p74
  rw [u.f222200, u.f222203] at p52
  have a52 : F 2 3 3 2 2 0 = 1/2 := by linear_combination -p52
  rw [a52] at p90
  have a90 : F 3 3 3 3 0 0 = 1/2 := by linear_combination p90
  rw [a90] at p91
  have a91 : F 3 3 3 3 0 1 = 1/2 := by linear_combination p91
  rw [u.f222203] at p56
  have a56 : F 2 3 3 3 2 2 = 1 := by linear_combination -p56
  rw [u.f212322] at p3
  have a3 : F 1 2 1 2 2 2 = 1 := by linear_combination p3
  rw [u.f123323, a56] at p7
  have a7 : F 1 2 3 2 2 2 = -1 := by linear_combination p7
  rw [a7] at p14
  have a14 : F 1 3 3 2 3 2 = -1 := by linear_combination -p14
  rw [u.f132232] at p9
  have a9 : F 1 3 1 3 3 3 = 1 := by linear_combination -p9
  rw [u.f222203] at p16
  have a16 : F 2 1 2 0 2 2 = 1 := by linear_combination -p16
  rw [u.f212322] at p20
  have a20 : F 2 1 3 3 2 3 = -1 := by linear_combination p20
  rw [u.f212122] at p41
  have a41 : F 2 3 1 2 2 3 = 1 := by linear_combination -p41
  rw [a41, a52] at p53
  have a53 : F 2 3 3 2 2 1 = 1/2 := by linear_combination p53
  rw [u.f222203, a41] at p23
  have a23 : F 2 2 1 3 3 2 = 1 := by linear_combination -p23
  rw [u.f212322, a23] at p59
  have a59 : F 3 1 2 3 3 2 = -1 := by linear_combination p59
  rw [a23] at p60
  have a60 : F 3 1 3 0 3 3 = 1 := by linear_combination p60
  rw [a60, a90] at p93
  have a93 : F 3 3 3 3 1 0 = 1/2 := by linear_combination -p93
  rw [a9, a93] at p94
  have a94 : F 3 3 3 3 1 1 = 1/2 := by linear_combination p94
  rw [a9, a60] at p61
  have a61 : F 3 1 3 1 3 3 = 1 := by linear_combination -p61
  rw [a20, a23] at p62
  have a62 : F 3 1 3 2 3 3 = -1 := by linear_combination p62
  rw [a59] at p42
  have a42 : F 2 3 1 3 3 3 = -1 := by linear_combination -p42
  rw [a23, a42] at p64
  have a64 : F 3 2 1 3 3 2 = -1 := by linear_combination p64
  rw [a41, a42] at p81
  have a81 : F 3 3 1 2 2 3 = -1 := by linear_combination p81
  rw [a23, a64] at p63
  have a63 : F 3 2 1 2 2 2 = -1 := by linear_combination -p63
  rw [a90, a93] at p13
  have a13 : F 1 3 3 1 3 0 = 1 := by linear_combination -2 * p13
  rw [a13] at p2
  have a2 : F 1 1 3 3 0 3 = 1 := by linear_combination -p2
  rw [a2] at p0
  have a0 : F 1 1 1 1 0 0 = 1 := by linear_combination -p0
  rw [a2] at p1
  have a1 : F 1 1 2 2 0 2 = 1 := by linear_combination -p1
  rw [a13] at p79
  have a79 : F 3 3 1 0 1 3 = 1 := by linear_combination p79
  rw [a79] at p57
  have a57 : F 3 1 1 3 3 0 = 1 := by linear_combination -p57
  rw [a1, a16] at p15
  have a15 : F 2 1 1 2 2 0 = 1 := by linear_combination -p15
  -- Propagation from the marked phase.
  rw [u.f132333, a73] at p72
  have a72 : F 3 2 3 0 3 3 = z := by linear_combination p72
  rw [a72] at p50
  have a50 : F 2 3 3 0 3 2 = z := by linear_combination -p50
  rw [u.f232333, a50, a72, a77] at p75
  have a75 : F 3 2 3 2 2 3 = z^2 := by linear_combination -p75
  rw [a46, a74, a75] at p66
  have a66 : F 3 2 2 1 2 3 = z^2 := by linear_combination p66
  rw [a66, a73] at p67
  have a67 : F 3 2 2 2 3 3 = -z^3 := by linear_combination -p67
  rw [a67] at p45
  have a45 : F 2 3 2 2 3 3 = -z^3 := by linear_combination -p45
  rw [a45, a53, a56] at p31
  have a31 : F 2 2 2 2 3 1 = -z^3/2 := by linear_combination -p31
  rw [a31] at p25
  have a25 : F 2 2 2 2 0 1 = -z^3/2 := by linear_combination p25
  rw [a25, a31] at p84
  have a84 : F 3 3 2 2 0 2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 nz)
    linear_combination -2 * p84
  rw [u.f132232, a13, a84] at p86
  have a86 : F 3 3 2 2 1 2 = 1 := by linear_combination p86
  rw [a25, a31, a63, a84] at p65
  have a65 : F 3 2 2 0 2 3 = -1 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 nz)
    linear_combination 2 * p65
  rw [a65, a84, a90] at p68
  have a68 : F 3 2 2 3 2 0 = -1/2 := by linear_combination p68
  rw [u.f222200, a65, a84] at p30
  have a30 : F 2 2 2 2 3 0 = -1/2 := by linear_combination p30
  rw [a30] at p70
  have a70 : F 3 2 2 3 3 0 = -1/2 := by linear_combination p70
  rw [u.f222200, a30] at p43
  have a43 : F 2 3 2 0 2 2 = -1 := by linear_combination 2 * p43
  rw [a43, a50, a56] at p89
  have a89 : F 3 3 3 2 2 2 = -z := by linear_combination -p89
  rw [a43, a68, a70] at p78
  have a78 : F 3 2 3 3 2 2 = -1 := by linear_combination -2 * p78
  rw [a30, a66, a86] at p27
  have a27 : F 2 2 2 2 1 0 = -z^2/2 := by linear_combination p27
  rw [a75, a78, a84] at p85
  have a85 : F 3 3 2 2 0 3 = -z^2 := by linear_combination p85
  rw [a13, a14, a85] at p87
  have a87 : F 3 3 2 2 1 3 = z^2 := by linear_combination -p87
  rw [u.f132232, a13, a65, a66] at p5
  have a5 : F 1 2 2 1 2 0 = -z^2 := by linear_combination p5
  rw [a5, u.f212122, a27] at p28
  have a28 : F 2 2 2 2 1 1 = 1/2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    linear_combination p28
  rw [a5, a7, u.f222203] at p29
  have a29 : F 2 2 2 2 1 3 = z^2 := by linear_combination -p29
  rw [a5] at p39
  have a39 : F 2 2 3 3 1 2 = -z^2 := by linear_combination p39
  rw [a1, u.f212322, u.f222203, a29] at p21
  have a21 : F 2 2 1 0 1 2 = -z^2 := by linear_combination p21
  rw [u.f222203, a85] at p47
  have a47 : F 2 3 2 3 2 3 = -z^2 := by linear_combination -p47
  rw [u.f222203, a47] at p38
  have a38 : F 2 2 3 3 0 3 = -z^2 := by linear_combination p38
  rw [a47] at p88
  have a88 : F 3 3 2 3 2 2 = -z^2 := by linear_combination p88
  rw [a38, a56] at p92
  have a92 : F 3 3 3 3 0 2 = -z^2 := by linear_combination p92
  rw [u.f132333, a13, a92] at p95
  have a95 : F 3 3 3 3 1 2 = z^2 := by linear_combination -p95
  rw [a65, a70, a88] at p96
  have a96 : F 3 3 3 3 2 0 = -z^2/2 := by linear_combination p96
  rw [a56, a96] at p54
  have a54 : F 2 3 3 2 3 0 = -z^2/2 := by linear_combination -p54
  rw [a13, a20, a54] at p55
  have a55 : F 2 3 3 2 3 1 = z^2/2 := by linear_combination p55
  rw [a13, a62, a96] at p97
  have a97 : F 3 3 3 3 2 1 = z^2/2 := by linear_combination p97
  rw [a52, a54, a78] at p76
  have a76 : F 3 2 3 2 3 2 = z^2 := by linear_combination 2 * p76
  rw [a23, a31] at p71
  have a71 : F 3 2 2 3 3 1 = -z^3/2 := by linear_combination p71
  rw [a25, u.f222203, a41, a43] at p69
  have a69 : F 3 2 2 3 2 1 = z^3/2 := by linear_combination p69
  rw [a43, a45] at p82
  have a82 : F 3 3 2 0 2 3 = z^3 := by linear_combination p82
  rw [a14, a82] at p4
  have a4 : F 1 2 2 0 2 1 = -z^3 := by linear_combination p4
  rw [a4] at p35
  have a35 : F 2 2 3 1 3 2 = -z^3 := by linear_combination -p35
  rw [a35, a41] at p22
  have a22 : F 2 2 1 1 0 2 = -z^3 := by linear_combination -p22
  rw [a5, u.f123323, a38] at p40
  have a40 : F 2 2 3 3 1 3 = -z^4 := by linear_combination -p40
  rw [a4, u.f123323, a50] at p51
  have a51 : F 2 3 3 1 3 2 = z^4 := by linear_combination p51
  rw [a1, a4, a5] at root
  have hz : z ^ 5 = 1 := by linear_combination -root
  refine ⟨hz,ext_cells h hz ?_⟩
  simp only [cells, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true]
  exact ⟨a0, a1, a2, a3, a4, a5, v.f122323, a7,
    u.f123323, a9, u.f132232, u.f132333, v.f133031, a13, a14, a15,
    a16, u.f212122, u.f212322, v.f213223, a20, a21, a22, a23,
    u.f222200, a25, u.f222203, a27, a28, a29, a30, a31,
    u.f222233, v.f222333, v.f223032, a35, v.f223233, v.f223302, a38, a39,
    a40, a41, a42, a43, v.f232122, a45, a46, a47,
    v.f232332, u.f232333, a50, a51, a52, a53, a54, a55,
    a56, a57, v.f312232, a59, a60, a61, a62, a63,
    a64, a65, a66, a67, a68, a69, a70, a71,
    a72, a73, a74, a75, a76, a77, a78, a79,
    v.f331103, a81, a82, v.f332123, a84, a85, a86, a87,
    a88, a89, a90, a91, a92, a93, a94, a95,
    a96, a97, a98⟩

/-- Complete unital gauge classification of the numerical pentagon. -/
theorem normalForm {F G : Table} (h : Coherent N F G 0) :
    phase F ^ 5 = 1 ∧ ∃ g : Gauge, UnitalGauge 0 g ∧ gauge g F = symbol (phase F) := by
  obtain ⟨g,u,v⟩ := fix h
  obtain ⟨root,e⟩ := determined (h.rescale u) v
  rw [phase_gauge] at root e
  exact ⟨root,g,u,e⟩

theorem gauge_iff {z w : ℂ} :
    (∃ g : Gauge, gauge g (symbol z) = symbol w) ↔ z = w := by
  constructor
  · rintro ⟨g,e⟩
    have h := phase_gauge (symbol z) g
    rwa [e, phase_symbol, phase_symbol, eq_comm] at h
  · rintro rfl
    exact ⟨1,by funext a b c t x y; simp [FSymbol.gauge]⟩

end CatLib.RepD10.Symbols
