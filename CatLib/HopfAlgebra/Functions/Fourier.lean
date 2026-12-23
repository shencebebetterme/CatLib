/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:10:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Basic
public import CatLib.HopfAlgebra.GroupLikeEmbedding
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Fourier equivalence of finite abelian group Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions
open Module MonoidAlgebra
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (k G : Type*) [Field k] [Group G] [Finite G]

/-- Multiplicative characters are group-like functions. -/
def characterMap : (G →* kˣ) →* GroupLike k (G → k) where
  toFun χ := ⟨fun x => χ x,by
    constructor
    · rw [counit_apply,map_one,Units.val_one]
    · apply tensor_ext
      intro x y
      rw [comul_apply,FiniteDual.pair_tmul,map_mul]
      rfl⟩
  map_one' := by apply GroupLike.ext; rfl
  map_mul' _ _ := by apply GroupLike.ext; rfl

theorem characterMap_injective : Function.Injective (characterMap k G) := by
  intro a b e
  ext x
  exact congrArg (fun g : GroupLike k (G → k) => g.val x) e

variable {G} {A : Type*} [Group A]

/-- Fourier transform associated to a perfect pairing between two groups. -/
def fourierOfPairing (e : A ≃* (G →* kˣ)) (card : Nat.card A = Nat.card G) [Finite A] :
    MonoidAlgebra k A ≃ₐc[k] (G → k) := by
  let g := (characterMap k G).comp e.toMonoidHom
  let f := liftGroupLikeBialgHom.comp (mapDomainBialgHom k g)
  have inj := (liftGroupLikeBialgHom_injective k (G → k)).comp
    (MonoidAlgebra.mapDomain_injective (R := k)
      ((characterMap_injective k G).comp e.injective))
  have dim : finrank k (MonoidAlgebra k A) = finrank k (G → k) := by
    let := Fintype.ofFinite G
    rw [finrank_eq_nat_card_basis (MonoidAlgebra.basis _ k),card,Module.finrank_pi,
      Nat.card_eq_fintype_card]
  exact BialgEquiv.ofBijective f ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).mp inj⟩

theorem fourierOfPairing_apply (e : A ≃* (G →* kˣ)) (card : Nat.card A = Nat.card G)
    [Finite A] (a : A) (g : G) :
    fourierOfPairing k e card (MonoidAlgebra.of k A a) g = e a g := by
  change liftGroupLikeBialgHom (R := k) (A := G → k)
    (mapDomainBialgHom k ((characterMap k G).comp e.toMonoidHom) (MonoidAlgebra.of k A a)) g = _
  simp [mapDomainBialgHom,liftGroupLikeBialgHom]
  rfl

-- Select the function Hopf algebra even when Lean can also construct a
-- direct sum coalgebra on the underlying finite product.
local instance (priority := high) functionCoalgebraStruct (M : Type*) [Monoid M] [Finite M] :
    CoalgebraStruct k (M → k) := (bialgebra (k := k) (M := M)).toCoalgebraStruct

/-- The group algebra of a cyclic group as functions on the standard cyclic group. -/
def cyclicFourier [IsAlgClosed k] [CharZero k] [Finite A] [IsCyclic A]
    {m : ℕ} [NeZero m] (card : Nat.card A = m) :
    MonoidAlgebra k A ≃ₐc[k] (Multiplicative (ZMod m) → k) := by
  let Z := Multiplicative (ZMod m)
  let a := (isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic A)).choose
  have gen : Subgroup.zpowers a = ⊤ :=
    (isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic A)).choose_spec
  let e := zmodMulEquivOfGenerator (g := a) (fun x => by rw [gen]; trivial) card
  let d := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Z k).some
  exact fourierOfPairing k (e.symm.trans d.symm) (Nat.card_congr e.symm.toEquiv)

end CatLib.FiniteFunctions
