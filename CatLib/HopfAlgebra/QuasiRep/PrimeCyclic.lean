module

public import CatLib.HopfAlgebra.QuasiRep.PrimeBlocks
public import CatLib.HopfAlgebra.QuasiRep.Commutative
public import CatLib.HopfAlgebra.QuasiRep.CharacterTransport
public import CatLib.HopfAlgebra.PrimeDimensionClassification
public import CatLib.HopfAlgebra.PrimeDimensionField

/-! # Prime-dimensional semisimple quasi-Hopf algebras (EGNO 9.14.6)

Over an algebraically closed field the prime-dimensional representation
category is pointed. The algebra is consequently commutative. Its coproduct
is that of an ordinary cyclic group algebra, with the associator determined
by the scalar cocycle on triples of characters. No extension of the base
field or change of multiplication is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} {H : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Ring H] [Algebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]

local notation "Cp" => Multiplicative (ZMod (finrank k H))
local notation "A" => MonoidAlgebra k (Cp)

/-- The split classification supplies both the gauge equivalence and the
actual cocycle. The equality on characters determines the associator tensor
uniquely by `Character.ext₃`. -/
theorem IsQuasiHopf.cyclic_of_prime {Q : QuasiBialgebra k H} (h : Q.IsQuasiHopf)
    (hp : (finrank k H).Prime) :
    ∃ (R : QuasiBialgebra k (A)) (χ : (Cp) ≃* WithConv ((A) →ₐ[k] k))
      (ω : (Cp) → (Cp) → (Cp) → kˣ),
      R.IsQuasiHopf ∧ R.delta = Bialgebra.comulAlgHom k (A) ∧
      R.counit = Bialgebra.counitAlgHom k (A) ∧ Nonempty (R.GaugeEquiv Q) ∧
      IsAssociatorCocycle ω ∧ (∀ a b, ω a 1 b = 1) ∧
      ∀ a b c, (ω a b c).val = Character.eval₃ (χ a) (χ b) (χ c) R.associator.val := by
  let : Fact (finrank k H).Prime := ⟨hp⟩
  let : CommRing H := { ‹Ring H› with mul_comm := fun a b => (h.commute_of_prime hp a b).eq }
  obtain ⟨s, hs⟩ := h
  let := s.ordinaryHopf
  let e : (A) ≃ₐc[k] H := PrimeDimension.kacZhu k H hp
  have card : Nat.card (Cp) = finrank k H :=
    (finrank_eq_nat_card_basis (MonoidAlgebra.basis (Cp) k)).symm.trans
      e.toAlgEquiv.toLinearEquiv.finrank_eq
  let : FiniteDimensional k (A) := Module.Finite.equiv e.toAlgEquiv.toLinearEquiv.symm
  obtain ⟨R, hR, hd, he, hg⟩ := Character.transport e Q ⟨s, hs⟩ rfl rfl
  let χ : (Cp) ≃* WithConv ((A) →ₐ[k] k) :=
    mulEquivOfPrimeCardEq card ((FiniteFunctions.card_characters k (A)).trans
      e.toAlgEquiv.toLinearEquiv.finrank_eq)
  refine ⟨R, χ, fun a b c => Character.coefficients R.associator (χ a) (χ b) (χ c),
    hR, hd, he, hg, ?_, ?_, fun _ _ _ => rfl⟩
  · intro a b c d
    simp only [map_mul]
    exact Character.scalar_pentagon R hd _ _ _ _
  · intro a b
    simp only [map_one]
    exact Character.scalar_unit R he _ _

end CatLib.QuasiBialgebra

namespace CatLib.PrimeDimension
open scoped CatLib.FiniteFunctions

/-- Over the rationals the split conclusion of 9.14.6 fails even
if one allows an arbitrary associator and gauge tensor. -/
theorem rationalCyclicFunctions_no_gauge :
    IsSemisimpleRing RationalCyclicFunctions ∧
    (Module.finrank ℚ RationalCyclicFunctions).Prime ∧
    (QuasiBialgebra.ofBialgebra ℚ RationalCyclicFunctions).IsQuasiHopf ∧
    ∀ (G : Type*) [Group G] (R : QuasiBialgebra ℚ (MonoidAlgebra ℚ G)),
      ¬ Nonempty (R.GaugeEquiv (QuasiBialgebra.ofBialgebra ℚ RationalCyclicFunctions)) := by
  refine ⟨inferInstance, finrank_rationalCyclicFunctions.symm ▸ Nat.prime_three,
    QuasiBialgebra.ofBialgebra_isQuasiHopf _ _, ?_⟩
  rintro G _ R ⟨e⟩
  exact rationalCyclicFunctions_not_groupAlgebra G ⟨e.e⟩

end CatLib.PrimeDimension
