/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:10:41 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.InvertibleForms
public import CatLib.Classification.RankFour.ExceptionalCodegrees

/-! # The two pairs of codegrees of a free invertible involution -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FreeInvolution
open CategoryTheory CategoryTheory.MonoidalCategory SelfDualSphericalization FusionCenter CharacterProjector Exceptional
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def root (t : ℝ) : ℝ := (t+Real.sqrt (t^2+4))/2

theorem root_square (t : ℝ) : (root t)^2=1+t*root t := by
  dsimp [root]
  linear_combination (1/4:ℝ)*Real.sq_sqrt (show 0≤t^2+4 by positivity)

theorem root_pos (t : ℝ) : 0<root t := by
  have sq := Real.sq_sqrt (show 0≤t^2+4 by positivity)
  dsimp [root]
  nlinarith only [sq,Real.sqrt_nonneg (t^2+4),abs_le.mp (le_refl |t|) |>.1,sq_abs t,
    sq_nonneg (Real.sqrt (t^2+4)+t)]

theorem other_neg (t : ℝ) : t-root t<0 := by
  apply (mul_lt_mul_iff_left₀ (root_pos t)).mp
  rw [zero_mul]
  nlinarith only [root_square t]

def mass (t : ℝ) := 2+2*t^2

theorem mass_pos (t : ℝ) : 0<mass t := by dsimp [mass]; positivity

theorem masses {t r : ℝ} (sq : r^2=1+t*r) :
    mass r*mass (t-r)=4*(t^2+4) ∧
    (mass r)⁻¹^2+(mass (t-r))⁻¹^2=1/4-1/(2*(t^2+4)) := by
  have prod : (t-r)*r= -1 := by linear_combination -sq
  have m : mass r*mass (t-r)=4*(t^2+4) := by
    dsimp [mass]
    linear_combination (4*r*(t-r)-4)*prod+8*sq
  refine ⟨m,?_⟩
  have total : mass r+mass (t-r)=2*(t^2+4) := by dsimp [mass]; linear_combination 4*sq
  let A := mass r
  let B := mass (t-r)
  let T := t^2+4
  have p : A*B=4*T := m
  have s : A+B=2*T := total
  have nz : A ≠0 := (mass_pos _).ne'
  have nb : B ≠0 := (mass_pos _).ne'
  have nt : T≠0 := by dsimp [T]; positivity
  change A⁻¹^2+B⁻¹^2=1/4-1/(2*T)
  have recipro : A⁻¹+B⁻¹=1/2 := by field_simp [nz,nb]; nlinarith only [p,s]
  have prod' : A⁻¹*B⁻¹=1/(4*T) := by rw [←mul_inv, p,one_div]
  calc
    _ = (A⁻¹+B⁻¹)^2-2*(A⁻¹*B⁻¹) := by ring
    _ = _ := by rw [recipro,prod']; field_simp [nt]; ring

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

def degrees (u v : ℝ) : Fin 4 → ℝ :=
  ![mass (root u),mass (u-root u),mass (root v),mass (v-root v)]

/-- The positive and negative signs of the involution give all four rows.
Their quadratic parameters are a+b and a−b. -/
theorem characters (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) {a b : ℕ}
    (tab : categoryTable ℂ e=freeInvolutionTable a b) :
    ∃ χ : Fin 4 → GrothendieckRing C →+* ℂ, Function.Injective χ ∧
      ∀ j,codegree (χ j)=(degrees ((a:ℝ)+b) ((a:ℝ)-b) j:ℂ) := by
  let u := (a:ℝ)+b
  let v := (a:ℝ)-b
  let r := root u
  let s := root v
  let row : Fin 4 → Fin 4 → ℝ :=
    ![![1,1,r,r],![1,1,u-r,u-r],![1,-1,s,-s],![1,-1,v-s,-(v-s)]]
  have laws (j i k : Fin 4) : row j i*row j k=∑ l,(categoryTable ℂ e i k l:ℝ)*row j l := by
    rw [tab]
    have a₁ : r*r=1+((a:ℝ)+b)*r := by simpa [←sq,r,u] using root_square u
    have a₂ : s*s=1+((a:ℝ)-b)*s := by simpa [←sq,s,v] using root_square v
    fin_cases j <;> fin_cases i <;> fin_cases k <;>
      norm_num [freeInvolutionTable,selfDualTable,row,Fin.sum_univ_four,Matrix.cons_val,u,v] <;>
      nlinarith only [a₁,a₂]
  choose ξ val using fun j => ModularDimension.character_of_table e (row j)
    (by rw [←hu,e.symm_apply_apply]; fin_cases j <;> simp [row]) (laws j)
  let χ (j) := Complex.ofRealHom.comp (ξ j)
  have value (j i) : χ j (GrothendieckRing.of (e i).rep)=(row j i:ℂ) := by simp [χ,val]
  have inj : Function.Injective χ := by
    intro i j eq
    have eqv (k) : row i k=row j k := Complex.ofReal_injective (by
      rw [←value,←value,eq])
    have g := eqv 1
    have x := eqv 2
    have rp : 0<r := root_pos _
    have rn : u-r<0 := other_neg _
    have sp : 0<s := root_pos _
    have sn : v-s<0 := other_neg _
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [row,Matrix.cons_val] at g <;> norm_num [row,Matrix.cons_val] at x <;> linarith)
  refine ⟨χ,inj,fun j => ?_⟩
  rw [codegree,←e.sum_comp,Fin.sum_univ_four]
  simp only [value,←Complex.ofReal_pow,←Complex.ofReal_add]
  apply congrArg ((↑):ℝ→ℂ)
  fin_cases j <;> norm_num [row,degrees,mass,Matrix.cons_val,r,s,u,v] <;> ring

end CatLib.RankFour.FreeInvolution
