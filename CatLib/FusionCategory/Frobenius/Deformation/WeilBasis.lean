/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:25:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.WeilMatrices

/-! # A single basis for all Frobenius reductions
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module IsLocalRing Filter Topology
variable {R K V I D : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]
    [Fintype D] [DecidableEq D] {G : Type} [Group G] [TopologicalSpace G]
    [IsLocalRing R] {L : MRep G D R} {ρ : Representation K G V}

def dominatingOrder (W : ValuationSubring K) (h : ∀ r : R, algebraMap R K r ∈ W) :
    Subalgebra R K where
  toSubsemiring := W.toSubring.toSubsemiring
  algebraMap_mem' := h

theorem Coefficients.weil [IsAlgClosed K] [FiniteDimensional K V]
    [Finite (ResidueField R)] [IsNoetherianRing R]
    (t : Adic L) (c : Coefficients (scalar (algebraMap R K) L) ρ)
    (s : ρ.IsIrreducible) {T : (End K V)ˣ} (d : LinearMap.det T.val = 1)
    (a : ℕ → G → G) (h : ∀ i : ℕ, ActsAt a ρ i (T^i))
    (W : ValuationSubring K) (u : ∀ r : R, algebraMap R K r ∈ W)
    (e : Basis I K V) :
    Nonempty (WeilMatrices I (dominatingOrder W u) ρ T.val) := by
  let := Module.compHom V (algebraMap R K)
  let := IsScalarTower.of_compHom R K V
  have it := c.integral_normalizer t s d a h
  obtain ⟨M,f,j,b,v⟩ := c.lattice e it (fun g => ⟨a 1 g,by simpa using h 1 g⟩)
  obtain ⟨B,k,l⟩ := dominating_basis W u M f e j
  let O := dominatingOrder W u
  let q : Matrix I I O →+* Matrix I I K := O.val.toRingHom.mapMatrix
  have inj : Injective q := Matrix.map_injective (f := O.val.toRingHom) Subtype.val_injective
  let p := LinearMap.toMatrixAlgEquiv B
  have lift (A : End K V) (z : ∀ x ∈ M, A x ∈ M) : ∃ U, q U = p A := by
    let U : Matrix I I O := Matrix.of fun i j => ⟨_,l _ (z _ (k j)) i⟩
    exact ⟨U,Matrix.ext fun i j => (LinearMap.toMatrixAlgEquiv_apply _ _ _ _).symm⟩
  choose X r using fun g => lift (ρ g) (b g)
  obtain ⟨Y,w⟩ := lift T.val v
  let G' : MRep G I O := {
    toFun := X
    map_one' := inj (by rw [r,map_one,map_one,map_one])
    map_mul' g j := inj (by rw [r,map_mul,map_mul,map_mul,r,r]) }
  refine ⟨B,G',Y,r,w,?_,cut_geometric t c (B := X) r,cut_powers w M f k v⟩
  apply (show Injective O.val.toRingHom from Subtype.val_injective)
  rw [map_one,RingHom.map_det]
  change (q Y).det = 1
  rw [w]
  exact (LinearMap.det_toMatrix B _).trans d

end CatLib.Frobenius.Deformation
