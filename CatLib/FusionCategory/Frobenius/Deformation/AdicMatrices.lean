/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:02:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.InfiniteReduction

/-! # Compatible matrices in the finite quotients of a complete local ring
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
open IsLocalRing External.Companion Filter Topology
variable {H : Type} [Group H] [TopologicalSpace H] [IsLocalRing R] {L : MRep H D R}
    {B : MRep G D R}

abbrev level (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ) :=
  Ideal.Quotient.mk (maximalIdeal R ^ n)

def Adic (L : MRep H D R) : Prop :=
  ∀ n x, ∀ᶠ y in 𝓝 x, scalar (level R n) L y = scalar (level R n) L x

theorem finite_lift [Finite S] (X : MRep G D S) :
    ∃ F : MRep (completion G) D S, (∀ x, ∀ᶠ y in 𝓝 x, F y = F x) ∧
      ∀ g, F (incl _ g) = X g := by
  let U := (Matrix D D S)ˣ
  let _ : TopologicalSpace U := ⊥
  have : DiscreteTopology U := ⟨rfl⟩
  obtain ⟨F,e⟩ := extend_compact X.toHomUnits
  exact ⟨(Units.coeHom _).comp F.toMonoidHom,fun x =>
    ((F.continuous.tendsto x).eventually (show ∀ᶠ y in 𝓝 (F x), y = F x from
      (isOpen_discrete {F x}).mem_nhds rfl)).mono
      (fun _ h => congrArg Units.val h),fun g => congrArg Units.val (e g)⟩

theorem approx_dense (x : completion G) {P : completion G → Prop} (a : ∀ᶠ y in 𝓝 x, P y) :
    ∃ g : G, P (incl _ g) := by
  obtain ⟨_,⟨g,rfl⟩,t⟩ := ((mem_closure_iff_frequently.mp (incl_dense G x)).and_eventually a).exists
  exact ⟨g,t⟩

omit [IsLocalRing R] in
theorem mod_iff {x y : R} {I : Ideal R} :
    x ≡ y [SMOD I • (⊤ : Submodule R R)] ↔ Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := by
  rw [SModEq.sub_mem,Ideal.Quotient.eq]
  change x - y ∈ I * ⊤ ↔ _
  rw [Ideal.mul_top]

variable [IsAdicComplete (maximalIdeal R) R]

theorem all_levels {x y : R} (h : ∀ n, level R n x = level R n y) : x = y := by
  apply sub_eq_zero.mp
  apply IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal R) R)
  intro n
  rw [mod_iff,map_zero,map_sub,sub_eq_zero]
  exact h n

theorem all_matrices {M N : Matrix D D R}
    (e : ∀ n, (level R n).mapMatrix M = (level R n).mapMatrix N) : M = N :=
  Matrix.ext fun i j => all_levels fun n => Matrix.ext_iff.mpr (e n) i j

theorem lift_element (x : ∀ n : ℕ, R ⧸ maximalIdeal R ^ n)
    (a : ∀ {m n : ℕ} (le : m ≤ n), Ideal.Quotient.factorPow (maximalIdeal R) le (x n) = x m) :
    ∃ v : R, ∀ n, level R n v = x n := by
  choose u e using fun n => Ideal.Quotient.mk_surjective (x n)
  obtain ⟨v,f⟩ := IsPrecomplete.prec
    (inferInstance : IsPrecomplete (maximalIdeal R) R) (f := u) (by
      intro m n le
      rw [mod_iff,e,← a le,← e n]
      rfl)
  exact ⟨v,fun n => ((mod_iff.mp (f n)).symm.trans (e n))⟩


theorem lift_matrix (N : ∀ n : ℕ, Matrix D D (R ⧸ maximalIdeal R ^ n))
    (a : ∀ {m n : ℕ} (le : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal R) le).mapMatrix (N n) = N m) :
    ∃ M : Matrix D D R, ∀ n, (level R n).mapMatrix M = N n := by
  choose u h using fun i j : D => lift_element (R := R) (fun n => N n i j)
    (fun le => Matrix.ext_iff.mpr (a le) i j)
  exact ⟨Matrix.of u,fun n => Matrix.ext fun i j => h i j n⟩

theorem extend_adic [IsNoetherianRing R] [Finite (ResidueField R)] (B : MRep G D R) :
    ∃ L : MRep (completion G) D R, Adic L ∧ ∀ g, L (incl _ g) = B g := by
  have ft (n : ℕ) : Finite (R ⧸ maximalIdeal R ^ n) := quotient_finite (n := n) le_rfl
  choose N c e using fun n => finite_lift (scalar (level R n) B)
  have a (x) {m n} (le : m ≤ n) :
      (Ideal.Quotient.factorPow (maximalIdeal R) le).mapMatrix (N n x) = N m x := by
    obtain ⟨g,t,u⟩ := approx_dense x ((c n x).and (c m x))
    rw [← t,← u,e,e]
    rfl
  choose M h using fun x => lift_matrix (R := R) (fun n => N n x) (a x)
  let L : MRep (completion G) D R :=
    { toFun := M
      map_one' := all_matrices fun n => by rw [h,map_one,map_one]
      map_mul' := fun x y => all_matrices fun n => by rw [h,map_mul,map_mul,h,h] }
  refine ⟨L,fun n x => ?_,fun g => all_matrices fun n => ?_⟩
  · exact (c n x).mono fun y t => (h y n).trans (t.trans (h x n).symm)
  exact (h _ n).trans (e n g)
end CatLib.Frobenius.Deformation
