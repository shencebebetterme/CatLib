/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:00:58 +08:00
-/
module

public import CatLib.Modular.WZW.TypeGLetter
public import CatLib.Modular.WZW.ExtremalLine
public import CatLib.Modular.WZW.MinusculeTensor
public import CatLib.Modular.WZW.G2Realizable
public import CatLib.Modular.WZW.MaximalHeight

/-! # The short fundamental module of G₂ has all seven weights

The specialized integral lattice gives a seven-dimensional upper bound.
The six short roots occur by Weyl symmetry. The middle of the short
simple-root string supplies the additional zero weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType CategoryTheory QuantumGroup QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {k : ℕ} (hk : 1 ≤ k)
local notation "D" => DynkinType.quantumDatum G₂ k
local notation "J" => Bool × Fin 3
local notation "A" => vector hk
local notation "X" => Weight.alcoveModule (A)
local notation "F" => WeightModule.forget (D) ⋙ FiniteModuleRep.forget ℂ (G₂.restricted k)

theorem seven_subquotient : IsSubquotientOf (X) (seven k) := by
  refine (A).subquotient_of_highest (x := G2Vector.basis (D) rfl 0) ?_ (A).realizable
  rw [show (A).val = Pi.single (1 : Fin 2) 1 by
    funext i
    change Fin 2 at i
    fin_cases i <;> simp [vector]]
  exact G2Vector.highest (D) rfl

theorem vector_bound {a : Fin 2 → ℤ} {x : (X).obj.V} (hx : (X).p.proj a x = x)
    (hne : x ≠ 0) (j : Fin 2) : a j ≤ 2 := by
  obtain ⟨Y,i,p,hi,hp⟩ := seven_subquotient hk
  have inj : Function.Injective i.val.hom.hom :=
    (ModuleCat.mono_iff_injective ((F).map i)).mp inferInstance
  have sur : Function.Surjective p.val.hom.hom :=
    (ModuleCat.epi_iff_surjective ((F).map p)).mp inferInstance
  obtain ⟨y,hy⟩ := sur x
  let z := Y.p.proj a y
  have nz : z ≠ 0 := by
    have e : (X).p.proj a (p.val.hom.hom y) = p.val.hom.hom z :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (WeightModule.comm p a)) y
    rw [hy,hx] at e
    intro eq
    rw [eq,map_zero] at e
    exact hne e
  by_contra! h
  apply nz
  apply inj
  have e : (seven k).p.proj a (i.val.hom.hom y) = i.val.hom.hom z :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (WeightModule.comm i a)) y
  rw [← e,map_zero]
  apply (seven k).p.basis.ext_elem
  intro b
  have ne : (seven k).p.degree b ≠ a :=
    fun he => (not_le_of_gt h) (he ▸ (G2Vector.bound (D) rfl b j).2)
  rw [WeightBasis.proj_repr,ite_eq_right ne,map_zero,Finsupp.zero_apply]

private def word : (J) → List (Fin 2)
  | (true,0) => []
  | (true,1) => [1]
  | (true,2) => [0,1]
  | (false,2) => [1,0,1]
  | (false,1) => [0,1,0,1]
  | (false,0) => [1,0,1,0,1]

private theorem word_degree (j : J) :
    Weyl.degree (G₂.quantumDatum 0) (word j) (eps 0) = step j := by
  rcases j with ⟨_ | _,i⟩ <;> fin_cases i <;> funext l <;>
    change Fin 2 at l <;> fin_cases l <;> rfl

theorem vector_mem (j : J) :
    G₂.dynkinCoordinates.symm (step j) ∈ Set.range (A).translate := by
  refine ⟨G₂.weylEquiv (G₂.wordEval (word j)), G₂.dynkinCoordinates.injective ?_⟩
  change G₂.dynkinCoordinates (G₂.onLattice _ (G₂.dynkinCoordinates.symm (A).degree)) = _
  rw [G₂.onLattice_word 0,Equiv.apply_symm_apply,Equiv.apply_symm_apply,vector_degree]
  exact word_degree j

theorem vector_step_index (j : J) : ∃! i : (X).Index, (X).p.degree i = step j := by
  obtain ⟨w,h⟩ := vector_mem hk j
  change G₂.onLattice w (A).vector = _ at h
  have e := (A).extremal_index w
  rwa [h,Equiv.apply_symm_apply] at e

theorem vector_zero_exists : ∃ i : (X).Index, (X).p.degree i = 0 := by
  obtain ⟨i,hi,_⟩ := vector_step_index hk (true,2)
  change (X).p.degree i = eps 2 at hi
  let x := (X).p.basis i
  have hx : (X).p.proj (eps 2) x = x := by
    unfold x
    rw [WeightBasis.proj_basis,ite_eq_left hi]
  have e : eps 2 1 = (↑(2 : ℕ) : ℤ) := rfl
  have h : (X).HighestAt 1 (eps 2) x := by
    refine ⟨(A).alcoveModule_integral _ _ hx,fun m hm => ?_⟩
    by_contra h'
    have g := vector_bound hk (((A).alcoveModule_integral _ _ hx).shift .pos 1 m).proj h' 1
    simp only [Pi.add_apply,e,displacement,(D).diag] at g
    omega
  let y := (X).obj.ρ (dp (D) .neg 1 1) x
  have hy : (X).p.proj 0 y = y := by
    have g : eps 2 + displacement (D) .neg 1 1 = 0 := by
      rw [short_degree]
      ext j
      change G₂.cartan 1 j + (↑(1 : ℕ) : ℤ) * (-G₂.cartan 1 j) = 0
      simp
    exact g ▸ (h.shift .neg 1 1).proj
  have ne : quantumInteger ℂ ((D).param 1) 2 ≠ 0 := by
    intro hne
    have hl := Nat.le_of_dvd (show 0 < 2 by decide)
      ((G₂.quantumInteger_eq_zero_iff k 1 2).mp hne)
    have hp := G₂.corootScale_pos 1
    unfold corootScale at hp
    have := Nat.le_mul_of_pos_left (k+G₂.dualCoxeter) hp
    have := G₂.one_lt_dualCoxeter
    omega
  have ny : y ≠ 0 := by
    have g := h.raise e (r := 1) (t := 1) (by decide) le_rfl
    rw [choose_one, Nat.sub_self,dp_zero,map_one,Module.End.one_apply] at g
    change (X).obj.ρ (dp (D) .pos 1 1) y = quantumInteger ℂ ((D).param 1) 2 • x at g
    intro hz
    rw [hz,map_zero] at g
    exact smul_ne_zero ne ((X).p.basis.ne_zero i) g.symm
  exact degree_of_proj (A).integrableModule hy ny

end CatLib.WZW.TypeG
