/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:38:40 +08:00
-/
import integrations.gln.MarkedCurves

/-! # Integrality for quasi-unipotent, cohomologically rigid configuration systems

The tame comparison, ordered test curves and pure companions give
the configuration-space statement directly in monodromy coordinates.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External External.Companion.Affine Affine.NormalExtension
open External.Companion.Specialization Arrangement Arrangement.Diagonal
open ColoredCoordinates ColoredBraid Sphere Filter Constituent
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {I : Type 1} {n p e : ℕ} {w : Fin n → I}
    {k V : Type} [Field k] [Finite k] [Fact p.Prime] [CharP k p]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem tame_geometry (w : Fin n → I) (size : 3 ≤ n) (big : n < p)
    (large : Nat.card (Option (Edge n)) < Nat.card k)
    (card : Nat.card k = p^e) (he : 0 < e) : TameGeometry w k p e := by
  have count : n ≤ Nat.card k := card.symm ▸ big.le.trans (Nat.le_self_pow he.ne' p)
  have hn : (n:AlgebraicClosure k) ≠ 0 := fun t =>
    big.not_ge (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff _ p _).mp t))
  obtain ⟨K,_,_,_,⟨M⟩⟩ := Detectors.frame w k
  obtain ⟨Y⟩ := frame_exists w k
  obtain ⟨s,φ,⟨A⟩,c,u,cover,r,_,act,h⟩ := prescribed_tame M Y hn (by omega) big card he
  exact ⟨s,φ,A,c,u,cover,act,h,fun U => ⟨(labelChart Y).B,labelTame Y p,
    label_continuous Y p,label_index Y p,marked_curves r size big count large _ A U⟩⟩

theorem eventually_tame (w : Fin n → I) (size : 3 ≤ n) (e : ℕ) (he : 0 < e) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], TameGeometry w (GaloisField p e) p e := by
  filter_upwards [eventually_gt_atTop n,eventually_gt_atTop (Nat.card (Option (Edge n)))]
    with p big count inst
  have card := GaloisField.card p e he.ne'
  exact tame_geometry w size big (card.symm ▸ count.trans_le (Nat.le_self_pow he.ne' p)) card he

/-- Integral model over a number field. The Jordan blocks of a twist
can be nontrivial. Only the eigenvalues have to be roots of unity. -/
theorem quasi_integrality (w : Fin n → I) (ρ : Representation ℂ (stabilizer w) V)
    (irr : ρ.IsIrreducible) (det : determinantFinite ρ)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ := by
  rcases le_or_gt 3 n with size|small
  · exact marked_configuration w (fun r _ =>
      marked_input V w r (eventually_tame w size _ (Nat.factorial_pos _))) ρ irr det q rig
  let := stabilizer_commutative w (by omega)
  exact integralModel_rank_one ρ
    (Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ) det

theorem twist_integrality (w : Fin n → I) : RigidIntegrality (twistData w) := by
  intro V _ _ _ σ irr det q z
  exact quasi_integrality w σ irr det
    (fun g m => q _ ⟨g,m,rfl⟩ g (Subgroup.mem_zpowers g))
    ((parabolic_iff_traceZero σ).mpr ((twistData_iff w _).mp z))

/-- The configuration-space statement with the cyclic disk-twist
model of the peripheral kernel. -/
theorem esnaultGroechenig : EsnaultGroechenig :=
  fun w => ⟨twistData w,cyclicTwists_peripheral w,twist_integrality w⟩

open Lean in
run_cmd do
  for name in [``tame_geometry, ``eventually_tame, ``quasi_integrality,
      ``twist_integrality, ``esnaultGroechenig] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
