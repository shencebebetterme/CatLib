/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:06:05 +08:00
-/
module

public import CatLib.FusionCategory.TwinAnomalyExtension
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.Models.GradedVec.Twist.EtaleLocalCenter
public import CatLib.Models.GradedVec.Twist.TwinIsomorphism
public import CatLib.GroupTheory.AssociatorCohomology

/-! # Lagrangian extensions and the anomaly of H/F

If [η] = 0 in H³(Q,ℂˣ), the center Z(Vec_Q^η) has the two Lagrangians
associated to 1 and Q. For Q ≠ 1 their degree-one multiplicities differ
in the untwisted presentation. Pulling them back through a braided equivalence
produces a second Lagrangian extension of A(H,F,γ,ε) when Q = H/F.

See Gai–Schäfer-Nameki–Warman, arXiv:2605.31602, Corollary II.12.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter LocalModules
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TwistedGradedVec

variable {Q : Type} [Group Q] [Finite Q]

/-- For |Q| ≠ 1 at least one of the Lagrangians associated with 1 ≤ Q
and Q ≤ Q is nonisomorphic to any prescribed algebra T in Z(Vec_Q). -/
theorem exists_other_lagrangian_of_untwisted (ne : Nat.card Q ≠ 1)
    (h : IsAssociatorCocycle (fun _ _ _ : Q => (1 : ℂˣ)))
    (T : Mon (Center (TwistedGradedVec _ h))) :
    ∃ B : Mon (Center (TwistedGradedVec _ h)),
      IsLagrangianAlgebra ℂ B.X ∧ ¬ Nonempty (B ≅ T) := by
  let := Fintype.ofFinite Q
  let n : IsNormalizedAssociator (fun _ _ _ : Q => (1 : ℂˣ)) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let law (H : Subgroup Q) :
      IsSubgroupAlgebraCochain (fun _ _ _ : Q => (1 : ℂˣ)) H (fun _ _ => 1) := by
    intro x y z
    simp
  let M (H : Subgroup Q) := (law H).fullSupport
  have lag (H : Subgroup Q) := ((M H).lagrangian_iff h n).mpr rfl
  by_cases e : Nonempty ((M ⊥).algebra h n ≅ T)
  · refine ⟨(M ⊤).algebra h n, lag ⊤, ?_⟩
    rintro ⟨t⟩
    obtain ⟨b⟩ := e
    let i := (Center.forget (TwistedGradedVec _ h)).mapIso ((Mon.forget _).mapIso (b ≪≫ t.symm))
    have eq : (⊥ : Subgroup Q).index = (⊤ : Subgroup Q).index :=
      ((M ⊥).unitMultiplicity h n).symm.trans
        ((Linear.homCongr ℂ i (Iso.refl (𝟙_ (TwistedGradedVec _ h)))).finrank_eq.trans
          ((M ⊤).unitMultiplicity h n))
    rw [Subgroup.index_bot, Subgroup.index_top] at eq
    exact ne eq
  · exact ⟨_, lag ⊥, e⟩

/-- If D ≃ᵇʳ Z(Vec_Q^η), |Q| ≠ 1 and [η] = 0, then D has a
Lagrangian algebra outside any prescribed isomorphism class. -/
theorem exists_other_lagrangian_of_trivial_twist {D : Type*} [Category* D]
    [FusionCategory ℂ D] [BraidedCategory D] {η : Q → Q → Q → ℂˣ}
    (hη : IsAssociatorCocycle η) (ne : Nat.card Q ≠ 1) (zero : hη.cohomologyClass = 0)
    (E : LinearBraidedEquivalence ℂ D (Center (TwistedGradedVec η hη))) (T : Mon D) :
    ∃ B : Mon D, IsLagrangianAlgebra ℂ B.X ∧ ¬ Nonempty (B ≅ T) := by
  let h : IsAssociatorCocycle (fun _ _ _ : Q => (1 : ℂˣ)) := by
    intro a b c d
    simp
  obtain ⟨j, hj⟩ := (hη.cohomologyClass_eq_iff h).mp (zero.trans (cohomologyClass_one h).symm)
  let := gaugeMonoidal hη h hj
  let U := E.trans (braidedEquivalence (changeTwist hη h))
  obtain ⟨M, lag, diff⟩ := exists_other_lagrangian_of_untwisted ne h (U.equiv.functor.mapMon.obj T)
  obtain ⟨L, hl, ⟨e⟩⟩ := IsLagrangianAlgebra.exists_preimage (k := ℂ) U.equiv (B := M) lag
  refine ⟨L, hl, ?_⟩
  rintro ⟨i⟩
  exact diff ⟨e ≪≫ U.equiv.functor.mapMon.mapIso i⟩

end TwistedGradedVec

namespace TwistedEtaleDatum
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (P : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (ne : P.F ≠ P.H)
local notation "𝒜" => Mon.X (P.algebra h n)
local notation "Q" => P.H ⧸ P.F.subgroupOf P.H
include ne

/-- Given A ≅ A(H,F) with F ≠ H, triviality of [η] in a presentation
of the local A-modules produces a Lagrangian extension A → B with
B ≇ A(F,F) as algebras in the ambient center. -/
theorem exists_other_lagrangian_of_trivial_anomaly_of_iso
    {A : Mon (Center (TwistedGradedVec ω h))} [IsCommMonObj A.X]
    (et : IsConnectedEtaleAlgebraObject ℂ A.X) (i : A ≅ P.algebra h n)
    {η : (Q) → (Q) → (Q) → ℂˣ} (hη : IsAssociatorCocycle η)
    (E : LinearBraidedEquivalence ℂ (LocalModules A.X) (Center (TwistedGradedVec η hη)))
    (zero : hη.cohomologyClass = 0) :
    ∃ B : Mon (Center (TwistedGradedVec ω h)), IsLagrangianAlgebra ℂ B.X ∧
      Nonempty (A ⟶ B) ∧ ¬ Nonempty (B ≅ P.cover.algebra h n) := by
  have size : Nat.card (Q) ≠ 1 := by
    rw [← Subgroup.index_eq_card]
    change P.F.relIndex P.H ≠ 1
    intro one
    exact ne (le_antisymm P.le (Subgroup.relIndex_eq_one.mp one))
  let f := i.hom ≫ P.inclusion h n
  have lift (u : A ⟶ P.cover.algebra h n) :
      ∃ a : P.cover.algebra h n ≅ P.cover.algebra h n, f ≫ a.hom = u := by
    obtain ⟨a, ha⟩ := P.coverExtension h n (i.inv ≫ u)
    refine ⟨a, ?_⟩
    unfold f
    rw [Category.assoc, ha, Iso.hom_inv_id_assoc]
  let := braidedFusion ℂ A.X et
  let := (braidedFusion ℂ A.X et).rigid
  obtain ⟨L, lag, diff⟩ := TwistedGradedVec.exists_other_lagrangian_of_trivial_twist
    hη size zero E (fromExtension f.hom).toMon
  let D : CommMon (LocalModules A.X) := { X := L.X, mon := L.mon, comm := lag.1.1.1 }
  let B := (ambientAlgebra A.X).obj D
  have nd := isMugerNondegenerate_center ℂ (C := TwistedGradedVec ω h)
  refine ⟨B.toMon, ambientAlgebra_lagrangian ℂ A.X et nd D lag,
    ⟨(extensionMap A.X D).hom⟩, ?_⟩
  rintro ⟨j⟩
  exact diff (iso_of_ambient_iso_of_transitive f lift D j)

/-- If F ≠ H and [η] = 0 on H/F, there is a Lagrangian extension A(H,F) → B
with B ≇ A(F,F) even after forgetting the two maps from A(H,F). -/
theorem exists_other_lagrangian_of_trivial_anomaly
    {η : (Q) → (Q) → (Q) → ℂˣ} (hη : IsAssociatorCocycle η)
    (E : LinearBraidedEquivalence ℂ (LocalModules (𝒜)) (Center (TwistedGradedVec η hη)))
    (zero : hη.cohomologyClass = 0) :
    ∃ B : Mon (Center (TwistedGradedVec ω h)), IsLagrangianAlgebra ℂ B.X ∧
      Nonempty (P.algebra h n ⟶ B) ∧ ¬ Nonempty (B ≅ P.cover.algebra h n) :=
  P.exists_other_lagrangian_of_trivial_anomaly_of_iso h n ne (P.connectedEtale h n)
    (Iso.refl _) hη E zero

/-- If F ≠ H and A(F,F) is the unique Lagrangian above A(H,F), up to
ambient algebra isomorphism, then [η] ≠ 0 in H³(H/F,ℂˣ). -/
theorem anomaly_of_unique_lagrangian
    {η : (Q) → (Q) → (Q) → ℂˣ} (hη : IsAssociatorCocycle η)
    (E : LinearBraidedEquivalence ℂ (LocalModules (𝒜)) (Center (TwistedGradedVec η hη)))
    (unique : ∀ B : Mon (Center (TwistedGradedVec ω h)), IsLagrangianAlgebra ℂ B.X →
      Nonempty (P.algebra h n ⟶ B) → Nonempty (B ≅ P.cover.algebra h n)) :
    hη.cohomologyClass ≠ 0 := by
  intro zero
  obtain ⟨B, lag, ext, diff⟩ :=
    P.exists_other_lagrangian_of_trivial_anomaly h n ne hη E zero
  exact diff (unique B lag ext)

end TwistedEtaleDatum
end CatLib
