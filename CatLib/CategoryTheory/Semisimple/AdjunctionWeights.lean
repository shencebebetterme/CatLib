/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:40:24 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Edge weights of a multiplicity-free self-adjoint functor

Choose splittings at the simple summands. Rotation of a projection is a
nonzero scalar multiple of the opposite inclusion. The ratio of the two
scalars in opposite directions contributes exactly the corresponding
summand of the unit followed by the counit. In particular rotations around
a loop always give weight one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Category Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [∀ X Y : M, FiniteDimensional k (X ⟶ Y)] [Fintype (SimpleClass M)] {F : M ⥤ M} [F.Additive] [F.Linear k]
    (ss : ∀ X : M, IsFiniteSemisimple X) (a : F ⊣ F)
    (m : SimpleClass M → SimpleClass M → ℕ)
    (entry : ∀ i j, Module.finrank k (j.rep ⟶ F.obj i.rep) = m i j)
    (small : ∀ i j, m i j ≤ 1) (sym : ∀ i j, m i j = m j i)

local notation "I" => SimpleClass M

include ss a entry small sym in
theorem adjunction_weights (t : k)
    (loop : ∀ i : I, a.unit.app i.rep ≫ a.counit.app i.rep = t • 𝟙 i.rep) :
    ∃ z : I → I → kˣ, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => m i j ≠ 0),
      (↑(z i j) : k) / z j i = t := by
  have span (i j : I) (u : j.rep ⟶ F.obj i.rep) (nu : u ≠ 0)
      (f : j.rep ⟶ F.obj i.rep) : ∃ c : k, c • u = f := by
    have lt : 0 < m i j := (entry i j) ▸
      (Module.finrank_pos_iff_exists_ne_zero (R:=k)).mpr ⟨u,nu⟩
    exact (finrank_eq_one_iff_of_nonzero' u nu).mp
      ((entry i j).trans (le_antisymm (small i j) lt)) f
  have edge (i j : I) : ∃ (u : j.rep ⟶ F.obj i.rep) (v : F.obj i.rep ⟶ j.rep),
      (m i j ≠ 0 → u ≫ v = 𝟙 _) ∧ (m i j = 0 → u = 0 ∧ v = 0) := by
    by_cases h : m i j = 0
    · exact ⟨0,0,fun n => (n h).elim,fun _ => ⟨rfl,rfl⟩⟩
    obtain ⟨u,nu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      ((entry i j).symm ▸ Nat.pos_of_ne_zero h)
    obtain ⟨v,r⟩ := (ss _).simple_map_retract nu
    exact ⟨u,v,fun _ => r,fun e => (h e).elim⟩
  choose u v hv using edge
  have off (i j l : I) (n : j ≠ l) : u i j ≫ v i l = 0 := by
    by_contra z
    let := (isIso_iff_nonzero _).mpr z
    apply n
    simpa only [SimpleClass.of_rep] using
      (SimpleClass.of_eq_iff.mpr ⟨asIso (u i j ≫ v i l)⟩)
  have total (i : I) : ∑ j, v i j ≫ u i j = 𝟙 _ := by
    apply map_ext_simple (𝟭 M) (ss (F.obj i.rep))
    intro j f
    change f ≫ _ = f ≫ 𝟙 _
    by_cases nf : f = 0
    · rw [nf,zero_comp,zero_comp]
    have nz : m i j ≠ 0 := by
      rw [← entry]
      exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,nf⟩).ne'
    have un : u i j ≠ 0 := fun e => id_nonzero _ (by rw [← (hv i j).1 nz,e,zero_comp])
    obtain ⟨c,rfl⟩ := span i j _ un f
    rw [Linear.smul_comp,Preadditive.comp_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
      ← assoc,(hv i j).1 nz,id_comp,comp_id]
    intro l _ n
    rw [← assoc,off i j l n.symm,zero_comp]
  have rot (i j : I) : ∃ c : kˣ, a.unit.app i.rep ≫ F.map (v i j) = (c : k) • u j i := by
    by_cases h : m i j = 0
    · exact ⟨1,by rw [((hv i j).2 h).2,((hv j i).2 ((sym j i).trans h)).1,
        F.map_zero,comp_zero,smul_zero]⟩
    have un : u j i ≠ 0 := fun e => id_nonzero _ (by
      rw [← (hv j i).1 (by rwa [sym]),e,zero_comp])
    obtain ⟨c,hc⟩ := span j i _ un (a.unit.app i.rep ≫ F.map (v i j))
    have ne : c ≠ 0 := by
      rintro rfl
      have z : v i j = 0 := by
        apply (a.homEquiv i.rep j.rep).injective
        rw [a.homEquiv_unit,a.homEquiv_unit,← hc,zero_smul,F.map_zero,comp_zero]
      exact id_nonzero _ (by rw [← (hv i j).1 h,z,comp_zero])
    exact ⟨Units.mk0 _ ne,hc.symm⟩
  choose z hz using rot
  have cap (i j : I) : F.map (u i j) ≫ a.counit.app i.rep = ((z j i : k)⁻¹) • v j i := by
    change (a.homEquiv j.rep i.rep).symm (u i j) = _
    apply (a.homEquiv j.rep i.rep).injective
    rw [Equiv.apply_symm_apply,a.homEquiv_unit,F.map_smul,Linear.comp_smul,hz,
      inv_smul_smul₀ (Units.ne_zero _)]
  refine ⟨z,fun i => ?_⟩
  apply smul_left_injective k (id_nonzero i.rep)
  have e : a.unit.app i.rep ≫ F.map (𝟙 (F.obj i.rep)) ≫ a.counit.app i.rep = t • 𝟙 i.rep := by
    erw [F.map_id,id_comp]; exact loop i
  rw [← total,F.map_sum,Preadditive.sum_comp,Preadditive.comp_sum] at e
  dsimp only
  rw [← e,Finset.sum_filter,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · erw [F.map_comp,assoc,cap,Linear.comp_smul,Linear.comp_smul,← assoc,hz,Linear.smul_comp,
      (hv j i).1 (by rwa [sym]),smul_smul,div_eq_mul_inv,mul_comm]
  · rw [((hv i j).2 (not_ne_iff.mp h)).1,comp_zero,F.map_zero,zero_comp,comp_zero,zero_smul]

end CatLib.Semisimple
