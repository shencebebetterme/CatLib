/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:54:50 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.SFamilyDimensions
public import CatLib.FusionCategory.Center.CharacterConstituents

/-! # The three nontrivial character constituents for S(m) -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SFamily
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter InducedUnit CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The two nonreal characters of codegree four give distinct central
simples of the same dimension. The complementary real row accounts for
the third nontrivial induced-unit constituent. -/
theorem three_constituents (x : Fin 4 ≃ SimpleClass C) (unit : x 0=fusionUnitClass ℂ)
    (p : PivotalStructure C) (hs : p.IsSpherical) {m : ℕ}
    (table : categoryTable ℂ x=dualPairTable 0 0 0 1 m m) (E : Embedding x p m) :
    ∃ b : Fin 3 ↪ ↥(inducedUnitSupport (C:=C)), ∀ j,
      E.σ (pivotalDimension ℂ p (b j).1.rep.1) =
        ((![E.d^2,1+(m:ℝ)*E.d,1+(m:ℝ)*E.d] j:ℝ):ℂ) := by
  let u := 2*(m:ℝ)-E.d
  have ud : u*E.d= -1 := by dsimp [u]; linear_combination -E.square
  have sq : u^2=1+2*(m:ℝ)*u := by dsimp [u]; linear_combination E.square
  have sc : (u:ℂ)*(u:ℂ)=1+2*(m:ℂ)*(u:ℂ) := by exact_mod_cast (by nlinarith only [sq] : u*u=1+2*(m:ℝ)*u)
  let row : Fin 3 → Fin 4 → ℂ := ![![1,1,(u:ℂ),(u:ℂ)],
    ![1,-1,Complex.I,-Complex.I],![1,-1,-Complex.I,Complex.I]]
  have laws (a : Fin 3) (i j : Fin 4) :
      row a i * row a j = ∑ k,(categoryTable ℂ x i j k:ℂ)*row a k := by
    rw [table]
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_four,dualPairTable,row,Matrix.cons_val,Complex.I_mul_I,sc] <;> ring
  choose χ val using fun a => ModularDimension.character_of_table x (row a)
    (by rw [←unit,x.symm_apply_apply]; fin_cases a <;> simp [row]) (laws a)
  have sep (a b : Fin 3) (ne : a≠b) : ∃ l : SimpleClass C,
      χ a (GrothendieckRing.of l.rep)≠χ b (GrothendieckRing.of l.rep) := by
    refine ⟨x 2,fun h => ?_⟩
    have bad := congrArg Complex.im h
    fin_cases a <;> fin_cases b <;> first | exact ne rfl | norm_num [val,row,Matrix.cons_val] at bad
  let f : Fin 3 → ℝ := ![2+2*u^2,4,4]
  have code (a) : dualCodegree (χ a)=(f a:ℂ) := by
    rw [dualCodegree,←x.sum_comp,Fin.sum_univ_four]
    simp only [character_dual_eq_conjugate,val]
    fin_cases a <;> norm_num [f,row,Matrix.cons_val,Complex.I_mul_I]
    ring
  obtain ⟨b,hb⟩ := character_constituents_at p hs E.σ χ sep (fun a => by
    rw [code]; apply Complex.ofReal_ne_zero.mpr; fin_cases a <;> dsimp [f] <;> positivity)
  refine ⟨b,fun j => ?_⟩
  rw [hb,E.global,code,←Complex.ofReal_div]
  apply congrArg ((↑):ℝ → ℂ)
  fin_cases j
  · dsimp [f]
    apply (div_eq_iff (show 2+2*u^2≠0 by positivity)).mpr
    linear_combination -2*(u*E.d-1)*ud
  · dsimp [f]; linarith only [E.square]
  · dsimp [f]; linarith only [E.square]

end CatLib.RankFour.SFamily
