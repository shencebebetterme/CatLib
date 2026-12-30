/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:00:59 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Frame

/-! # Fixing the three edge gauges and the remaining loop signs -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Connection

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Vertex → C} {X G : C ⥤ C}
    [X.Additive] [G.Additive] [X.Linear ℂ] [G.Linear ℂ]
    {χ : G ⋙ X ≅ X ⋙ G} {p : Parameter}

namespace Frame
variable (J : Frame V χ p)
include J

theorem edge_gauge : ∃ K : Frame V χ p, K.cells.Tree := by
  obtain ⟨r,n,w,_⟩ := J.cells.nonzero
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq
    (p.a/J.cells.S 0 1 1 0) (by decide : 0 < (2 : ℕ))
  have nx : x ≠ 0 := fun e => div_ne_zero p.a_ne r (by rw [← hx,e]; norm_num)
  let y := x * J.cells.S 0 1 1 3 / p.a
  let z := y * J.cells.S 1 3 3 2 / p.b
  have ny : y ≠ 0 := div_ne_zero (mul_ne_zero nx n) p.a_ne
  have nz : z ≠ 0 := div_ne_zero (mul_ne_zero ny w) p.b_ne
  let u := Gauge.tree x y z nx ny nz
  refine ⟨J.change u Gauge.one,?_,?_,?_⟩
  · rw [J.change_cell]
    change x * 1 / (1 * x⁻¹) * _ = _
    rw [mul_one,one_mul,div_inv_eq_mul,← pow_two,hx,div_mul_cancel₀ _ r]
  · rw [J.change_cell]
    change x * 1 / (1 * y) * _ = _
    dsimp only [y]
    field_simp [nx,n,p.a_ne]
  · rw [J.change_cell]
    change y * 1 / (1 * z) * _ = _
    dsimp only [z]
    field_simp [ny,w,p.b_ne]

theorem loop_gauge {t : ℂ} (H : J.cells.Coordinates t 1) (e : t^2 = 1)
    {q : ℂ} (a : q^2 = p.square) : ∃ K : Frame V χ p, K.cells.Normal q := by
  have u := H.square_right e
  have v := (Cells.Coordinates.square_equal (M := J.cells)).trans u
  have nq : q ≠ 0 := fun z => p.square_ne (by rw [← a,z]; norm_num)
  have nv : J.cells.S 2 2 3 3 ≠ 0 := fun z => p.square_ne (by rw [← v,z]; norm_num)
  let x := t * q / J.cells.S 2 2 3 3
  let z := J.cells.S 2 3 2 3 / q
  have x2 : x^2 = 1 := by
    unfold x
    rw [div_pow,mul_pow,e,a,v,one_mul,div_self p.square_ne]
  have z2 : z^2 = 1 := by
    unfold z
    rw [div_pow,u,a,div_self p.square_ne]
  let w := Gauge.loops x t x2 e
  let l := Gauge.loops z 1 z2 (one_pow _)
  let K := J.change w l
  have g : K.cells.Tree := by
    constructor <;> rw [J.change_cell]
    · simpa [w,l,Gauge.loops] using H.root
    · simpa [w,l,Gauge.loops] using H.next
    · simpa [w,l,Gauge.loops] using H.third
  refine ⟨K,⟨g,one_ne_zero,?_,?_⟩,?_,?_⟩
  · rw [J.change_cell,H.loop]
    change 1 * 1 / (1 * t) * _ = _
    field_simp [H.ne]
  · rw [J.change_cell,H.center,e]
    change t * 1 / (1 * t) * _ = _
    simp [H.ne]
  · rw [J.change_cell]
    change x * 1 / (1 * t) * _ = _
    dsimp only [x]
    field_simp [H.ne,nv]
  · rw [J.change_cell]
    have nu : J.cells.S 2 3 2 3 ≠ 0 := fun i => p.square_ne (by rw [← u,i]; norm_num)
    change 1 * 1 / (z * 1) * _ = _
    dsimp only [z]
    field_simp [nu,nq]

/-- A normalized frame exists for any choice of the common square root. -/
theorem normal {q : ℂ} (a : q^2 = p.square) : ∃ K : Frame V χ p, K.cells.Normal q := by
  obtain ⟨K,h⟩ := J.edge_gauge
  obtain ⟨t,s,H⟩ := Cells.coordinates h
  obtain ⟨F⟩ := K.pentagon
  obtain ⟨e,rfl⟩ := H.normalized F
  exact K.loop_gauge H e a

end Frame

end CatLib.RankFour.HaagerupH1
