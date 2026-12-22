/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:48:56 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicPaths
public import CatLib.FusionCategory.Braid.Tower.Comparison

/-! # Recovering the signs of the three crossing eigenvalues from the trace -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic.Table
open CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable {r : RibbonStructure C} (T : Table r)
local notation "a" => T.A
local notation "b" => T.B
local notation "q" => T.q
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
local notation "w" => twistScalar ℂ r (T.B 0)
local notation "X" => SimpleClass.rep (T.B 0)
open Category MonoidalLinear Limits

theorem q_zero : q 0 = w^2 + (w^2)⁻¹ := by
  have h : q 0 = q 2 ^ 2 - 2 := T.step 2
  rw [h,T.dimension_two]
  have nz := twist_ne (r:=r) (b 0)
  field_simp
  ring

theorem q_one : w^8 * q 1 = w^3 + w^4 := by
  have h : q 1 = q 0 ^ 2 - 2 := T.step 0
  rw [h,T.q_zero]
  have nz := twist_ne (r:=r) (b 0)
  field_simp
  linear_combination T.primitive.pow_eq_one

private theorem signs {u v y : ℂ} (hu : u^2 = 1) (hv : v^2 = w^6) (hy : y^2 = w^7)
    (h : u + v + y * q 1 = w^2 * q 0) : u = 1 ∧ v = -w^3 ∧ y = w^8 := by
  have nz := twist_ne (r:=r) (b 0)
  have eq : w^2 * q 0 = 1 + w^4 := by rw [T.q_zero]; field_simp; ring
  have h1 : (1:ℂ) + w^4 ≠ 0 := by
    rw [← eq]
    exact mul_ne_zero (pow_ne_zero _ nz) ((T.db 0) ▸ ribbonSimpleDimension_ne_zero r (b 0))
  have h2 : w^3 + w^4 ≠ 0 := by
    rw [← T.q_one]
    exact mul_ne_zero (pow_ne_zero _ nz) ((T.db 1) ▸ ribbonSimpleDimension_ne_zero r (b 1))
  have h3 : w^3 ≠ 1 := fun e => (by decide : ¬ 9 ∣ 3) ((T.primitive.pow_eq_one_iff_dvd 3).mp e)
  have a1 : u = 1 ∨ u = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hu)
  have a2 : v = -w^3 ∨ v = w^3 := (sq_eq_sq_iff_eq_or_eq_neg.mp
    (show v^2 = (w^3)^2 by rw [hv,← pow_mul])).symm
  have a3 : y = w^8 ∨ y = -w^8 := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [hy,← pow_mul,show 8*2 = 9+7 by decide,pow_add,T.primitive.pow_eq_one,one_mul])
  rw [eq] at h
  rcases a1 with rfl|rfl <;> rcases a2 with rfl|rfl <;> rcases a3 with rfl|rfl <;>
    simp only [neg_mul,T.q_one] at h
  · exact ⟨rfl,rfl,rfl⟩
  · exact (h2 (by linear_combination -h/2)).elim
  · exact (pow_ne_zero 3 nz (by linear_combination h/2)).elim
  · exact (pow_ne_zero 4 nz (by linear_combination -h/2)).elim
  · exfalso; have : (1:ℂ) = 0 := by linear_combination -h/2
    exact one_ne_zero this
  · exfalso
    have bad : w^4 = w^6 := by linear_combination -h/2 - T.ninth
    exact (by decide : (4:ℕ) ≠ 6) (T.primitive.pow_inj (by decide) (by decide) bad)
  · exact (h3 (by linear_combination h/2)).elim
  exact (h1 (by linear_combination -h/2)).elim

def OnLine (j : SimpleClass C) (z : ℂ) : Prop :=
  ∀ f : j.rep ⟶ X ⊗ X, f ≫ (w • (β_ X X).hom) = z • f

private theorem on_all (j : L) : ∃ z, T.OnLine j z ∧ (Edge X (b 0) j → z^2 = t j) := by
  by_cases h : Edge X (b 0) j
  · obtain ⟨f,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (occurs_iff.mp h)
    have e : Module.finrank ℂ (j.rep ⟶ X ⊗ X) = 1 :=
      le_antisymm (T.multiplicityFree _ _) (occurs_iff.mp h)
    have span := (finrank_eq_one_iff_of_nonzero' f n).mp e
    obtain ⟨c,hc⟩ := span (f ≫ (w • (β_ X X).hom))
    refine ⟨c,?_,fun _ => smul_left_injective ℂ n ?_⟩
    · intro u
      obtain ⟨l,rfl⟩ := span u
      rw [Linear.smul_comp,← hc,smul_comm]
    have sq := channelCrossing_sq ℂ r (b 0) j f
    change (f ≫ (w • (β_ X X).hom)) ≫ (w • (β_ X X).hom) = _ at sq
    rwa [← hc,Linear.smul_comp,← hc,smul_smul,← pow_two] at sq
  refine ⟨0,fun f => ?_,fun hh => (h hh).elim⟩
  have e : f = 0 := by by_contra n; exact h (occurs_of_in n)
  simp [e]

theorem spectrum : T.OnLine (a 0) 1 ∧ T.OnLine (a 2) (-w^3) ∧ T.OnLine (b 1) (w^8) := by
  choose z hz hs using T.on_all
  have e := twist_sq_dimension ℂ r (b 0)
  have tr (i : L) : LinearMap.trace ℂ _ (channelCrossing ℂ r (b 0) i) =
      z i * fusionMultiplicity ℂ X X i.rep := by
    have eq : channelCrossing ℂ r (b 0) i = z i • LinearMap.id := by
      ext f
      exact hz i f
    rw [eq,map_smul,LinearMap.trace_id,smul_eq_mul]
    rfl
  simp_rw [tr] at e
  have main := T.square 0 (fun i => z i * d i)
  rw [← T.unit,T.da,T.da,T.db] at main
  have eq : z (a 0) + z (a 2) + z (b 1) * q 1 = w^2 * q 0 := by
    rw [← T.db 0]
    refine Eq.trans ?_ e.symm
    simp only [show sign 0 = 1 by rfl,show sign 2 = 1 by rfl,mul_one,zero_add] at main
    rw [← main]
    apply Finset.sum_congr rfl
    intro i _
    change _ = d i * _
    ring
  obtain ⟨h0,_,h2,h4,_⟩ := T.twists
  obtain ⟨u,v,y⟩ := T.signs ((hs _ ((T.edge 3 0).mpr (by decide))).trans h0)
    ((hs _ ((T.edge 3 2).mpr (by decide))).trans h2)
    ((hs _ ((T.edge 3 4).mpr (by decide))).trans h4) eq
  rw [← u,← v,← y]
  exact ⟨hz _,hz _,hz _⟩

end CatLib.SmallGlobal.Cubic.Table
