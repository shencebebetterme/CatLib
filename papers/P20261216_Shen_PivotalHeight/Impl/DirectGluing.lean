/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:37:42 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Rank24
public import papers.P20261216_Shen_PivotalHeight.Impl.UniversalRank
public import CatLib.FusionCategory.Center.PivotalChargeUniqueness
public import CatLib.FusionCategory.Grading.SmallRank
public import CatLib.Models.WZW.SymplecticFour.IsingGalois
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Direct gluing with the eleventh Galois conjugate

The symplectic factor is fixed. The positive modular category on the
right is arbitrary. In small rank, triviality of its invertibles gives
a nonpivotal category with both universal grading groups trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight FusionCenter BalancedCover
open WZW.SymplecticFour
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 4096

variable {M : Witt.Model ℂ} {R : M.C} [MonObj R]

private theorem inv_conjugate (X : Witt.Model ℂ) (σ : ℂ ≃+* ℂ)
    (triv : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C)) :
    ∀ V : (X.conjugate σ).C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ (X.conjugate σ).C) :=
  triv

private theorem symplectic_input :
    ∃ X : Witt.Model ℂ,
      (∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C)) ∧
      Nonempty (IsingExtension X (Ising.ζ ^ 7) (Ising.ζ ^ 15)) := by
  obtain ⟨σ,h⟩ := CyclotomicProjection.power_automorphism (N := 16) (k := 11)
    (by decide) (by decide)
  exact ⟨E.conjugate σ.toRingEquiv, inv_conjugate E σ.toRingEquiv E_invertible,
    exists_ising_extension_11 σ.toRingEquiv (h _ Ising.ζ_primitive.pow_eq_one)⟩

section Gluing
variable (hR : IsConnectedEtaleAlgebraObject ℂ R)
    {r : RibbonStructure M.C} (hr : PositiveRibbon r)
    (n : IsingNumbering (M.condense R hR) (localPositiveRibbon (X := M) hr R hR)
      ((Ising.ζ ^ 15)⁻¹))

/-- The three right local branches determine a direct gluing with the
eleventh conjugate of the symplectic example. -/
theorem direct_gluing : ∃ B : Blocks n.e, Nonempty (Direct B) := by
  obtain ⟨X,triv,⟨x⟩⟩ := symplectic_input
  have hz : IsPrimitiveRoot (Ising.ζ ^ 15) 16 :=
    Ising.ζ_primitive.pow_of_coprime 15 (by decide)
  have ha : Ising.ζ ^ 7 * (Ising.ζ ^ 15)⁻¹ = -1 := by
    rw [← div_eq_mul_inv, div_eq_iff (hz.ne_zero (by decide)), ← Ising.ζ_pow_eight,
      ← pow_add, show 8 + 15 = 7 + 16 by decide, pow_add, Ising.ζ_pow_sixteen, mul_one]
  exact direct_of_ising hR hr (X.tensorProduct M) triv x hz ha n

/-- Proposition 10.3 for any given positive right factor and its Ising
extension. This includes the characterization of nonpivotal rank below 48. -/
theorem proposition_10_3_gluing :
    ∃ B : Blocks n.e, Nonempty (Direct B) ∧
      B.boundary.rank = 6 * Module.finrank ℂ (R ⟶ R) ∧ B.Lifts (branch n.e 1) ∧
      (∀ j : ℕ, 0 < j → B.boundary.height = j →
        max 4 (2 ^ j) ≤ Module.finrank ℂ (R ⟶ R)) ∧
      ((B.boundary.height = ⊤ ∧ B.boundary.rank < 48) ↔
        (2 ≤ Module.finrank ℂ (R ⟶ R) ∧ Module.finrank ℂ (R ⟶ R) ≤ 7 ∧
         ∀ g : (Skeleton M.C)ˣ, ¬ Occurs g (branch n.e 1))) := by
  obtain ⟨B,⟨G⟩⟩ := direct_gluing hR hr n
  obtain ⟨rank,lifts,bound⟩ := proposition_10_3 G
  exact ⟨B,⟨G⟩,rank,lifts,bound,G.below_48⟩

end Gluing

section Groups
variable {I : Type} [Fintype I] {e : I ≃ SimpleClass (LocalModules R)} (B : Blocks e)
    (triv : ∀ V : M.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ M.C))

include triv in
/-- The two factors exhaust the center of the boundary category.
Triviality of their invertibles therefore descends to the center. -/
theorem Blocks.center_trivial (Z : Center B.boundary.C) (hZ : IsTensorInvertible Z) :
    Nonempty (Z ≅ 𝟙_ (Center B.boundary.C)) := by
  let := RightModules.negativeFusion ℂ B.A B.lag.1
  let J := ModularHeight.lift B.A B.lag.1
  let : J.IsEquivalence := by
    let := B.lag.1.1.1
    let comm := RightModules.commutative_reverse B.A
    let nr := nondegenerate_reverse B.D.nd
    let := reverseBraiding B.D.C
    let := comm
    have rev : IsLagrangianAlgebra ℂ B.A :=
      ⟨⟨⟨comm,B.lag.1.1.2⟩,B.lag.1.2⟩,B.lag.2⟩
    let := RightModules.rigid ℂ B.A rev.1.1.2
    let := RightModules.fusion ℂ B.A rev.1
    exact CentralCondensation.lagrangian_induction ℂ B.A rev nr
  let F := J.asEquivalence.inverse
  let : J.asEquivalence.functor.Monoidal := (ModularHeight.braided B.A B.lag.1).toMonoidal
  let : F.Monoidal := J.asEquivalence.inverseMonoidal
  obtain ⟨t⟩ := B.prod.trivial_invertibles B.trivial triv (F.obj Z) (hZ.map F)
  exact ⟨F.preimageIso (t ≪≫ Functor.Monoidal.εIso F)⟩

include triv in
theorem Blocks.group_trivial (lt : B.boundary.rank < 60) :
    Subsingleton B.boundary.group :=
  trivial_grading_of_rank_lt_sixty ℂ B.boundary.C lt (B.center_trivial triv)

end Groups

variable {e : Fin 3 ≃ SimpleClass (LocalModules R)} {B : Blocks e}

/-- With no nontrivial invertibles on the right, the local fermion has
no invertible lift. The rank bound then gives the two trivial gradings
and the rank multiplier for Theorem 5.7. -/
theorem Direct.universal_of_trivial (G : Direct B)
    (triv : ∀ V : M.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ M.C))
    (lt : B.boundary.rank < 48) :
    B.boundary.height = ⊤ ∧ Subsingleton B.boundary.group ∧
    Subsingleton B.boundary.marked ∧ UniversalRank B.boundary.rank := by
  let := LocalModules.braidedFusion ℂ R G.h
  let := (LocalModules.braidedFusion ℂ R G.h).rigid
  obtain ⟨w,_,o⟩ := G.fermion
  have top : B.boundary.height = ⊤ := by
    apply B.infinite_of_trivial G.h w o (G.matches w o)
    intro g
    apply Units.ext
    have inv : IsTensorInvertible ((fromSkeleton M.C).obj g.val) :=
      (isTensorInvertible_iff_isUnit _).mpr (by rw [toSkeleton_fromSkeleton_obj]; exact g.isUnit)
    exact (toSkeleton_fromSkeleton_obj g.val).symm.trans (toSkeleton_eq_toSkeleton_iff.mpr
      (triv _ inv))
  let group := B.group_trivial triv (lt.trans (by decide))
  have np := (pivotalHeight_eq_top_iff _).mp top
  have hz : signDegree B.boundary.C ∈ commutator (markedGroup B.boundary.C) := by
    by_contra h
    exact np ((pivotal_iff_signDegree _).mpr h)
  exact ⟨top,group,markedGroup_subsingleton B.boundary.C hz,
    (theorem_5_7_rank _).mpr ⟨B.boundary,rfl,top,group⟩⟩

/-- In particular, every positive right factor with trivial invertibles
and vacuum squared norm at most seven supplies a rank multiplier below 48. -/
theorem direct_universal_of_trivial (hR : IsConnectedEtaleAlgebraObject ℂ R)
    {r : RibbonStructure M.C} (hr : PositiveRibbon r)
    (n : IsingNumbering (M.condense R hR) (localPositiveRibbon (X := M) hr R hR)
      ((Ising.ζ ^ 15)⁻¹))
    (triv : ∀ V : M.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ M.C))
    (small : Module.finrank ℂ (R ⟶ R) ≤ 7) :
    2 ≤ Module.finrank ℂ (R ⟶ R) ∧ UniversalRank (6 * Module.finrank ℂ (R ⟶ R)) := by
  obtain ⟨D,⟨G⟩,rank,_,_,iff⟩ := proposition_10_3_gluing hR hr n
  have lt : D.boundary.rank < 48 := by omega
  obtain ⟨top,_,_,univ⟩ := G.universal_of_trivial triv lt
  exact ⟨(iff.mp ⟨top,lt⟩).1,rank ▸ univ⟩

end CatLib.PivotalHeight
