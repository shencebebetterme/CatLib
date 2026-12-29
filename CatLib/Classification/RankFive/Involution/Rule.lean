/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:21:42 +08:00
-/
module

public import CatLib.Classification.RankFive.MixedInvolution
public import CatLib.Classification.RankFive.Commutativity
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionRing.Table.Subrings
public import CatLib.CategoryTheory.Semisimple.HomMultiplicity

/-!
# The multiplication table of a mixed involution in rank five

The fixed label is 2 and the moving labels are 3 and 4. Associativity with
the involution and Frobenius reciprocity leave five multiplicities and the
duality of the moving pair. No braiding or pivotal structure is needed.
See S. Palcoux, *Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §§9.1 and 10, pp. 17–19.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Action of the nontrivial invertible in the order `1,g,Z,X,Y`. -/
def act : Fin 5 → Fin 5 := ![1,0,2,4,3]

/-- Duality can only choose whether or not to exchange the last pair. -/
def dual (s : Bool) : Fin 5 → Fin 5 := if s then ![0,1,2,4,3] else id

/-- Coefficients of the noninvertible products. The moving labels are
dual to one another only in the symmetric case `a = b`. -/
structure Parameters where
  a : ℕ
  b : ℕ
  m : ℕ
  r : ℕ
  l : ℕ
  dualSwap : Bool
  symmetric : dualSwap = true → a = b

namespace Parameters
variable (p : Parameters)

def n : ℕ := p.a + p.b
def t : ℤ := (p.a : ℤ) - p.b

/-- Multiplication by rows, in the same order as the numbering. -/
def table : FusionTable 5 :=
  let I := ![1,0,0,0,0]
  let G := ![0,1,0,0,0]
  let Z := ![0,0,1,0,0]
  let X := ![0,0,0,1,0]
  let Y := ![0,0,0,0,1]
  let ZZ := ![1,1,p.l,p.r,p.r]
  let XZ := ![0,0,p.r,p.m,p.m]
  let XX := ![if p.dualSwap then 0 else 1,if p.dualSwap then 1 else 0,p.m,p.a,p.b]
  let XY := ![if p.dualSwap then 1 else 0,if p.dualSwap then 0 else 1,p.m,p.b,p.a]
  ![![I,G,Z,X,Y],![G,I,Z,Y,X],![Z,Z,ZZ,XZ,XZ],![X,Y,XZ,XX,XY],![Y,X,XZ,XY,XX]]

end Parameters

section Table
variable {t : FusionTable 5} {d : Fin 5 → Fin 5} (h : t.Laws 0 d)
  (c : ∀ i j k, t i j k = t j i k) (g : ∀ i j, t 1 i j = if act i = j then 1 else 0)

include h c g in
private theorem dual_cases : ∃ s, d = dual s := by
  have d0 : d 0 = 0 := by simpa using (h.coeff_unit 0 0).symm.trans (h.leftUnit 0 0)
  have d1 : d 1 = 1 := by simpa [act] using (h.coeff_unit 1 1).symm.trans (g 1 0)
  have d2 : d 2 = 2 := by
    have q := h.dual_mul 1 2 2
    rw [d1,c (d 2) 1,g,g] at q
    exact (by decide : ∀ i, (if act 2 = 2 then 1 else 0 : ℕ) =
      (if act i = i then 1 else 0) → i = 2) _ q
  have inj := (show Function.Involutive d from h.dual_involutive).injective
  have perm (i : Fin 5) (hi : i = 3 ∨ i = 4) : d i = 3 ∨ d i = 4 := by
    have n0 := inj.ne (show i ≠ 0 by omega)
    have n1 := inj.ne (show i ≠ 1 by omega)
    have n2 := inj.ne (show i ≠ 2 by omega)
    rw [d0] at n0
    rw [d1] at n1
    rw [d2] at n2
    omega
  have diff := inj.ne (show (3 : Fin 5) ≠ 4 by decide)
  rcases perm 3 (by decide) with d3|d3
  · have d4 : d 4 = 4 := (perm 4 (by decide)).resolve_left (by omega)
    exact ⟨false,by funext i; fin_cases i <;> assumption⟩
  · have d4 : d 4 = 3 := (perm 4 (by decide)).resolve_right (by omega)
    exact ⟨true,by funext i; fin_cases i <;> assumption⟩

include h g in
private theorem translate (i j k : Fin 5) : t (act i) j k = t i j (act k) := by
  have q := h.assoc 1 i j k
  have a (l : Fin 5) : act l = k ↔ l = act k := by
    exact (by decide : ∀ i j, act i = j ↔ i = act j) l k
  simpa [g,a] using q

include h c g in
/-- Normal form before imposing any dimension or arithmetic restrictions. -/
theorem read : ∃ p : Parameters, t = p.table ∧ d = dual p.dualSwap := by
  obtain ⟨s,rfl⟩ := dual_cases h c g
  have d2 : dual s 2 = 2 := by cases s <;> rfl
  have d3 : dual s 3 = if s then 4 else 3 := by cases s <;> rfl
  have left (i j : Fin 5) : t 4 i j = t 3 i (act j) := translate h g 3 i j
  have right (i j : Fin 5) : t i 4 j = t 3 i (act j) := (c ..).trans (left i j)
  have sq (j : Fin 5) : t 4 4 j = t 3 3 j := by
    rw [left,right,show act (act j) = j from (by decide : ∀ i, act (act i) = i) j]
  have z (i j : Fin 5) : t 2 i j = t 2 j i := by simpa only [d2] using h.reciprocity 2 i j
  have z4 (i : Fin 5) : t 2 i 4 = t 2 i 3 := (translate h g 2 i 3).symm
  have z31 : t 2 3 1 = 0 := (z 3 1).trans ((c 2 1 3).trans ((g 2 3).trans (by decide)))
  have z21 : t 2 2 1 = 1 := (z 2 1).trans ((c 2 1 2).trans ((g 2 2).trans (by decide)))
  have z32 : t 2 3 2 = t 2 2 3 := z 3 2
  have x30 : t 3 3 0 = if s then 0 else 1 := by rw [h.coeff_unit,d3]; cases s <;> decide
  have x31 : t 3 3 1 = if s then 1 else 0 := by
    have q := right 3 0
    rw [h.coeff_unit,d3] at q
    exact q.symm.trans (by cases s <;> decide)
  have x32 : t 3 3 2 = t 2 3 3 := by
    rw [h.reciprocity,d3]
    cases s
    · exact c ..
    · exact (left 2 3).trans ((c 3 2 4).trans (z4 3))
  have symm (hs : s = true) : t 3 3 3 = t 3 3 4 := by
    subst s
    exact (h.dual_mul 3 3 3).trans (sq 4)
  let p : Parameters := ⟨t 3 3 3,t 3 3 4,t 2 3 3,t 2 2 3,t 2 2 2,s,symm⟩
  refine ⟨p,?_,rfl⟩
  have z20 : t 2 2 0 = 1 := by simp [h.coeff_unit,d2]
  have z30 : t 2 3 0 = 0 := by simp [h.coeff_unit,d2]
  have g' (i j) : t i 1 j = if act i = j then 1 else 0 := (c ..).trans (g ..)
  have zz (k) : t 3 2 k = t 2 3 k := c ..
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [h.leftUnit,h.rightUnit,g,g',sq,left,right,zz,z4,z21,z20,z30,z31,z32,
      x30,x31,x32,act,p,Parameters.table]

end Table

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (o : InvolutionOrbit C)
set_option quotPrecheck false
local notation "e" => o.label
local notation "X" => ((e) 3).rep
local notation "G" => ((e) 1).rep

theorem point_action (i : Fin 5) : Nonempty (G ⊗ ((e) i).rep ≅ ((e) (act i)).rep) := by
  let u := eqToIso (congrArg SimpleClass.rep o.unit) ≪≫ fusionUnitClassRepIso ℂ
  fin_cases i
  · exact ⟨whiskerLeftIso G u ≪≫ ρ_ G⟩
  · exact o.point_square
  · exact o.fixed
  · exact o.swap
  · exact ⟨whiskerLeftIso G o.swap.some.symm ≪≫ (α_ G G X).symm ≪≫
      whiskerRightIso (o.point_square.some ≪≫ u) X ≪≫ λ_ X⟩

theorem point_row (i j : Fin 5) : categoryTable ℂ o.label 1 i j = if act i = j then 1 else 0 := by
  change Module.finrank ℂ (((e) j).rep ⟶ G ⊗ ((e) i).rep) = _
  rw [(Linear.homCongr ℂ (Iso.refl _) (o.point_action i).some).finrank_eq,
    simpleClass_hom_finrank]
  simp [eq_comm]

include o in
theorem rank : Fintype.card (SimpleClass C) = 5 :=
  (Fintype.card_congr o.label).symm.trans (Fintype.card_fin _)

theorem normalForm : ∃ p : Parameters, (categoryTable ℂ o.label) = p.table ∧
    (fun i => o.label.symm (fusionDualClass ℂ (o.label i))) = dual p.dualSwap := by
  have h := categoryTable_laws ℂ o.label
  rw [← o.unit, Equiv.symm_apply_apply] at h
  exact InvolutionOrbit.read h
    (fun i j k => multiplicity_comm o.rank (o.label i) (o.label j) (o.label k)) o.point_row

/-- The five structure constants and the duality of the moving pair. -/
def parameters : Parameters := o.normalForm.choose

theorem eq_table : (categoryTable ℂ o.label) = o.parameters.table :=
  o.normalForm.choose_spec.1

theorem dual_label (i : Fin 5) :
    o.label (dual o.parameters.dualSwap i) = fusionDualClass ℂ (o.label i) := by
  rw [parameters,← o.normalForm.choose_spec.2,Equiv.apply_symm_apply]

theorem table_laws : o.parameters.table.Laws 0 (dual o.parameters.dualSwap) := by
  have h := categoryTable_laws ℂ o.label
  rw [← o.unit,Equiv.symm_apply_apply,o.eq_table] at h
  simpa only [← o.dual_label, Equiv.symm_apply_apply] using h

theorem relabels : Relabels (categoryRule ℂ C) o.parameters.table := by
  rw [← o.eq_table]
  exact (categoryTable_relabels ℂ o.label).symm
end CatLib.RankFive.InvolutionOrbit
