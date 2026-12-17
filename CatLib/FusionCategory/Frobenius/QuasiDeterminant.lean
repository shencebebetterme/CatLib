/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:21:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointTrace
public import CatLib.FusionCategory.Frobenius.RankTwoConfiguration

/-! # Quasi-unipotent disk twists force finite determinant -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid ColoredBraid Sphere
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem unipotent_det (A : End ℂ V) (h : IsNilpotent (A-1)) :
    LinearMap.det A = 1 := by
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  suffices ∀ x ∈ A.charpoly.roots, x = 1 by
    generalize A.charpoly.roots = l at *
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih =>
      rw [Multiset.prod_cons,this a (Multiset.mem_cons_self ..),one_mul]
      exact ih (fun x hx => this x (Multiset.mem_cons_of_mem hx))
  intro x hx
  have e := (End.hasEigenvalue_iff_isRoot_charpoly A x).mpr
    ((Polynomial.mem_roots (LinearMap.charpoly_monic A).ne_zero).mp hx)
  obtain ⟨v,hv⟩ := e.exists_hasEigenvector
  have he : End.HasEigenvalue (A-1) (x-1) := by
    apply End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨End.mem_eigenspace_iff.mpr ?_,hv.2⟩
    rw [LinearMap.sub_apply,hv.apply_eq_smul,End.one_apply,sub_smul,one_smul]
  exact sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (he.isNilpotent_of_isNilpotent h))

theorem quasi_finite_determinant {I : Type*} {n : ℕ} {w : Fin n → I}
    (ρ : Representation ℂ (stabilizer w) V)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g) :
    (Set.range fun g => LinearMap.det (ρ g)).Finite := by
  let := (intervalGenerators_finite w).fintype
  let δ := LinearMap.det.comp ρ
  have roots (g : intervalGenerators w) : ∃ m : ℕ, 0 < m ∧ δ g.val ^ m = 1 := by
    obtain ⟨m,hm,e⟩ := q _ (intervalGenerators_twist w g.property)
    exact ⟨m,hm,by rw [← map_pow]; exact unipotent_det _ e⟩
  choose m pos eq using roots
  let r := ∏ g, m g
  have hr : 0 < r := Finset.prod_pos fun g _ => pos g
  have pure : Subgroup.closure (intervalGenerators w) ≤ (δ ^ r).ker := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    let a : intervalGenerators w := ⟨g,hg⟩
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ a)
    change (δ ^ r) g = 1
    rw [MonoidHom.pow_apply]
    change δ a.val ^ (∏ i, m i) = 1
    rw [hb,pow_mul,eq,one_pow]
  rw [← intervalGenerators_kernel] at pure
  apply (Polynomial.nthRootsFinset (Nat.card (Equiv.Perm (Fin n)) * r)
    (1 : ℂ)).finite_toSet.subset
  rintro _ ⟨g,rfl⟩
  apply (Polynomial.mem_nthRootsFinset (Nat.mul_pos Nat.card_pos hr) _).mpr
  change δ g ^ _ = 1
  rw [pow_mul,← map_pow,← MonoidHom.pow_apply]
  apply pure
  rw [MonoidHom.mem_ker,map_pow,pow_card_eq_one']

end CatLib.Frobenius.External
