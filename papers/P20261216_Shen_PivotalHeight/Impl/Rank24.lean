/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:12:01 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Direct
public import papers.P20261216_Shen_PivotalHeight.Impl.AdjointRows
public import papers.P20261216_Shen_PivotalHeight.Impl.Gluing
public import CatLib.FusionCategory.ModularHeight.IsingUniqueness
public import CatLib.Models.Ising.Witt

/-! # Gluing the two Ising extensions in the rank-24 example

The positive local spin determines the braided equivalence. The ambient
spin determines the sign of the spin block of the resulting algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight FusionCenter Witt.Product
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

variable {X M D : Witt.Model ℂ} {z a : ℂ}

private theorem left_data (x : IsingExtension X a z) (i : Fin 3) :
    Module.finrank ℂ ((x.F.objects i).obj.A ⟶ (x.F.objects i).obj.A) = 2 ∧
    x.r.θ.hom.app (x.F.objects i).obj.A = (![1,-1,a] i : ℂ) • 𝟙 (x.F.objects i).obj.A := by
  fin_cases i
  · exact ⟨x.normK, x.twistK.trans (one_smul ℂ _).symm⟩
  · exact ⟨x.normF, x.twistF.trans (neg_one_smul ℂ _).symm⟩
  · exact ⟨x.normS, x.twistS⟩

variable {R : M.C} [MonObj R] (hR : IsConnectedEtaleAlgebraObject ℂ R)
  {r : RibbonStructure M.C} (hr : PositiveRibbon r)

private theorem branch_twists
    (n : IsingNumbering (M.condense R hR) (localPositiveRibbon (X := M) hr R hR) z)
    (i : Fin 3) :
    r.θ.hom.app (branch n.e i) = (![1,-1,z] i : ℂ) • 𝟙 (branch n.e i) := by
  let := hR.1.1
  let := LocalModules.braidedFusion ℂ R hR
  let := (LocalModules.braidedFusion ℂ R hR).rigid
  let e : Fin 3 ≃ SimpleClass (LocalModules R) := n.e
  let s : RibbonStructure (LocalModules R) := localPositiveRibbon (X := M) hr R hR
  have h : s.θ.hom.app (e i).rep = (![1,-1,z] i : ℂ) • 𝟙 (e i).rep := by
    rw [← twistScalar_smul_id ℂ, show twistScalar ℂ s (e i) = _ from n.twist i]
  have q := congrArg (LocalModules.forget R).map h
  rw [Functor.map_smul] at q
  exact q

/-- Glue Ising factors of opposite positive spins. If the left ambient
spin differs from the left positive spin by a sign, the product twist is
negative on precisely the spin summand. -/
theorem direct_of_ising (p : Witt.Product X M D)
    (trivial : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (x : IsingExtension X a z) (hz : IsPrimitiveRoot z 16) (ha : a * z⁻¹ = -1)
    (n : IsingNumbering (M.condense R hR) (localPositiveRibbon (X := M) hr R hR) z⁻¹) :
    ∃ B : Blocks n.e, Nonempty (Direct B) := by
  let := hR.1.1
  let := LocalModules.braidedFusion ℂ R hR
  let := (LocalModules.braidedFusion ℂ R hR).rigid
  let := x.hK.1.1
  let := LocalModules.braidedFusion ℂ x.K x.hK
  let := (LocalModules.braidedFusion ℂ x.K x.hK).rigid
  have ht : PositiveRibbon (localPositiveRibbon (X := M) hr R hR) :=
    LocalModules.positiveRibbon R hR hr
  obtain ⟨E⟩ := x.F.opposite_equivalent hz n ht
  let B := Blocks.ofGluing p trivial x.K x.hK R hR n.e E x.r r
  let iso (i : Fin 3) : B.H i ≅ (x.F.objects i).obj.A :=
    (LocalModules.forget x.K).mapIso (x.F.dual_partner hz n ht E i).some
  have ltw (i : Fin 3) : x.r.θ.hom.app (B.H i) = (![1,-1,a] i : ℂ) • 𝟙 (B.H i) :=
    twist_iso (iso i) (left_data x i).2
  refine ⟨B, ⟨{
    h := hR, r := r, positive := hr,
    left := fun i => (Linear.homCongr ℂ (iso i) (iso i)).finrank_eq.trans (left_data x i).1,
    q := ![1,-1,z⁻¹], inj := ising_twist_injective hz.inv, twist := branch_twists hR hr n,
    unit := n.unit, spin := n.fixed.some, fermion := ?_, signs := ?_}⟩⟩
  · let w := ((isTensorInvertible_iff_isUnit _).mp n.fermion.invertible).unit
    refine ⟨w, rfl, orderOf_eq_prime ?_ ?_⟩
    · rw [sq]
      apply Units.ext
      have h := toSkeleton_eq_toSkeleton_iff.mpr n.fermion.square
      rw [Skeleton.toSkeleton_tensorObj, ← Skeleton.one_eq] at h
      exact h
    · intro e
      exact n.fermion.ne_unit (toSkeleton_eq_toSkeleton_iff.mp (congrArg Units.val e))
  · intro i
    have eq : (![1,-1,a] i : ℂ) * ![1,-1,z⁻¹] i = (if i = 2 then -1 else 1) := by
      fin_cases i <;> simp [ha]
    rw [← eq]
    exact p.ribbon_pair_scalar x.r r (ltw i) (branch_twists hR hr n i)

/-- The adjoint branching rows supply two invertible lifts of the fermion.
The corresponding two pivotal structures both have slope of order two. -/
theorem Direct.of_adjoint {e : Fin 3 ≃ SimpleClass (LocalModules R)} {B : Blocks e}
    (G : Direct B) (V : AdjointRows.Embedding e) :
    B.boundary.rank = 24 ∧ B.boundary.height = 1 ∧
    Nat.card (PivotalStructure B.boundary.C) = 2 ∧
    (∀ p : PivotalStructure B.boundary.C, orderOf (pivotalSlopeAut ℂ p) = 2) ∧
    ¬ AdmitsSphericalStructure B.boundary.C := by
  let := LocalModules.braidedFusion ℂ R G.h
  let v := Blocks.vacuumIso G.h 0 G.unit
  let a : branch e 0 ≅ R := (LocalModules.forget R).mapIso v
  have norm : Module.finrank ℂ (R ⟶ R) = 4 :=
    (Linear.homCongr ℂ a a).finrank_eq.symm.trans (V.matrix 0 0)
  obtain ⟨rank,lifts,_⟩ := proposition_10_3 G
  obtain ⟨ht,count,orders⟩ := lifts.height (n := 1) V.counting V.squareOrder
  have hn : B.boundary.height = 1 := by simpa using ht
  exact ⟨by rw [rank,norm], hn, count, orders, fun h =>
    one_ne_zero (hn.symm.trans ((pivotalHeight_eq_zero_iff _).mpr h))⟩

/-- The direct rank-24 construction, with left spin exponents 7 and 15
and the opposite positive spin on the right. -/
theorem rank24
    (trivial : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (x : IsingExtension X (Ising.ζ ^ 7) (Ising.ζ ^ 15))
    (n : IsingNumbering (M.condense R hR) (localPositiveRibbon (X := M) hr R hR)
      ((Ising.ζ ^ 15)⁻¹))
    (V : AdjointRows.Embedding n.e) :
    ∃ B : Blocks n.e, Nonempty (Direct B) ∧
      B.boundary.rank = 24 ∧ B.boundary.height = 1 ∧
      Nat.card (PivotalStructure B.boundary.C) = 2 ∧
      (∀ p : PivotalStructure B.boundary.C, orderOf (pivotalSlopeAut ℂ p) = 2) ∧
      ¬ AdmitsSphericalStructure B.boundary.C := by
  have hz : IsPrimitiveRoot (Ising.ζ ^ 15) 16 :=
    Ising.ζ_primitive.pow_of_coprime 15 (by decide)
  have ha : Ising.ζ ^ 7 * (Ising.ζ ^ 15)⁻¹ = -1 := by
    rw [← div_eq_mul_inv, div_eq_iff (hz.ne_zero (by decide)), ← Ising.ζ_pow_eight,
      ← pow_add, show 8 + 15 = 7 + 16 by decide, pow_add, Ising.ζ_pow_sixteen, mul_one]
  obtain ⟨B,⟨G⟩⟩ := direct_of_ising hR hr (X.tensorProduct M) trivial x hz ha n
  exact ⟨B,⟨G⟩,G.of_adjoint V⟩

/-- The minimum is taken over *all* direct Ising gluings of height one,
including those with an arbitrary positive third factor. -/
def DirectRank (d : ℕ) : Prop :=
  ∃ (N : Witt.Model ℂ) (T : N.C) (_ : MonObj T)
    (a : Fin 3 ≃ SimpleClass (LocalModules T)) (D : Blocks a),
    Nonempty (Direct D) ∧ D.boundary.height = 1 ∧ D.boundary.rank = d

theorem directRank_le (d : ℕ) : DirectRank d → 24 ≤ d := by
  rintro ⟨N,T,m,a,D,⟨H⟩,ht,rfl⟩
  exact H.minimal ht

end CatLib.PivotalHeight
