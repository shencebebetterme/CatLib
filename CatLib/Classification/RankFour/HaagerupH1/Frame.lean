/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:00:02 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Loop
public import CatLib.Classification.RankFour.HaagerupH1.FivePaths
public import CatLib.Classification.RankFour.HaagerupH1.Rigidity
public import CatLib.FusionCategory.Connection.FiveRegular

/-! # Normalized frames of the horizontal and vertical actions -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Connection

/-- A change of edge bases that keeps the bend coefficients fixed. -/
structure Gauge where
  w : Vertex → Vertex → ℂ
  ne : ∀ x y, w x y ≠ 0
  inv : ∀ x y, Edge x y → w x y * w y x = 1

namespace Gauge

def tree (x y z : ℂ) (a : x ≠ 0) (b : y ≠ 0) (c : z ≠ 0) : Gauge where
  w := ![![1,x,1,1],![x⁻¹,1,1,y],![1,1,1,z⁻¹],![1,y⁻¹,z,1]]
  ne i j := by fin_cases i <;> fin_cases j <;> simp [a,b,c]
  inv i j _ := by fin_cases i <;> fin_cases j <;> simp [a,b,c]

def loops (x y : ℂ) (a : x^2 = 1) (b : y^2 = 1) : Gauge where
  w := ![![1,1,1,1],![1,1,1,1],![1,1,x,1],![1,1,1,y]]
  ne i j := by
    have h : x ≠ 0 := by intro u; rw [u] at a; norm_num at a
    have l : y ≠ 0 := by intro u; rw [u] at b; norm_num at b
    fin_cases i <;> fin_cases j <;> simp [h,l]
  inv i j _ := by fin_cases i <;> fin_cases j <;> simp [← pow_two,a,b]

def one : Gauge := loops 1 1 (one_pow _) (one_pow _)

end Gauge

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Vertex → C} {X G : C ⥤ C}
    [X.Additive] [G.Additive] [X.Linear ℂ] [G.Linear ℂ]
    {χ : G ⋙ X ≅ X ⋙ G} {p : Parameter}

/-- The input is a pair of self-adjoint translations and their crossing,
with full evaluation at the unit on fivefold products. -/
structure Frame (V : Vertex → C) (χ : G ⋙ X ≅ X ⋙ G) (p : Parameter) where
  basis : Basis ℂ V
  h : Vertical V X Edge
  g : Vertical V G Edge
  a : X ⊣ X
  u : G ⊣ G
  flat : FlatCap χ a.counit
  flat' : FlatCap χ.symm u.counit
  norm : h.Normalized basis a p.d
  norm' : g.Normalized basis u p.d
  full : FullAt (V 0) (slideFive χ) (Y := 𝟭 C) (Iso.refl G)

namespace Frame
variable (J : Frame V χ p)

def cells : Cells p :=
  weightedCells J.basis J.h J.g χ J.a J.u J.flat J.flat' p.d p.d_ne J.norm J.norm'

theorem entries : J.cells.D = cell J.basis J.h J.g χ := by
  funext x i v z
  exact mul_div_cancel_left₀ _ (p.d_ne i)

theorem pentagon : Nonempty J.cells.Flat := by
  obtain ⟨P,r,t⟩ := exists_pentavalent J.basis J.h J.g χ 0 1 3 3 1
    (by decide) (by decide) (by decide) (by decide) (by decide) J.full
  exact ⟨⟨P,r,by rw [J.entries]; exact t⟩⟩

def change (w t : Gauge) : Frame V χ p :=
  { J with
    h := J.h.rescale w.w w.ne
    g := J.g.rescale t.w t.ne
    norm := J.norm.rescale w.w w.ne w.inv
    norm' := J.norm'.rescale t.w t.ne t.inv }

theorem change_cell (w t : Gauge) (x i v z : Vertex) :
    (J.change w t).cells.S x i v z =
      (w.w x i * t.w i z / (t.w x v * w.w v z)) * J.cells.S x i v z := by
  simp only [cells,weightedCells,change,cell_rescale]
  ring

end Frame

end CatLib.RankFour.HaagerupH1
