/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:52:56 +08:00
-/
module

public import CatLib.ConformalBlocks.Coinvariants

/-! # Changing insertions and lifting operators on current coinvariants -/

@[expose] public section

namespace CatLib.ConformalBlocks

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M]
  [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Passing to a quotient insertion leaves coinvariants unchanged if its
kernel consists of current relations. The geometric problem in BK 7.3.3–4
is to verify this inclusion for the maximal integrable quotient. -/
noncomputable def coinvariants_quotient (B : LieSubmodule R L M)
    (h : B.toSubmodule ≤ currentRelations R L M) :
    CurrentCoinvariants R L (M ⧸ B) ≃ₗ[R] CurrentCoinvariants R L M := by
  let A := currentRelations R L M
  have eq : A.map B.toSubmodule.mkQ = currentRelations R L (M ⧸ B) := by
    have e := LieSubmodule.map_bracket_eq (⊤ : LieSubmodule R L M)
      (LieSubmodule.Quotient.mk' B) (⊤ : LieIdeal R L)
    rw [LieModuleHom.map_top, LieSubmodule.Quotient.range_mk'] at e
    exact congrArg LieSubmodule.toSubmodule e
  exact (Submodule.quotEquivOfEq _ _ eq.symm).trans
    (Submodule.quotientQuotientEquivQuotient B.toSubmodule A h)

/-- The isomorphism retains the representative of each class. -/
@[simp] theorem coinvariants_quotient_mk (B : LieSubmodule R L M)
    (h : B.toSubmodule ≤ currentRelations R L M) (m : M) :
    coinvariants_quotient R L M B h
      ((currentRelations R L (M ⧸ B)).mkQ (B.toSubmodule.mkQ m)) =
      (currentRelations R L M).mkQ m := rfl

/-- An operator with current-valued commutators preserves the space of
current relations (the descent step in BK 7.4.5–8). -/
theorem preserves_currentRelations (D : M →ₗ[R] M) (δ : L → L)
    (h : ∀ x : L, ∀ m : M, D ⁅x,m⁆ = ⁅x,D m⁆ + ⁅δ x,m⁆) :
    currentRelations R L M ≤ (currentRelations R L M).comap D := by
  have mem (x : L) (m : M) : ⁅x,m⁆ ∈ currentRelations R L M :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  conv_lhs =>
    unfold currentRelations
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
  apply Submodule.span_le.mpr
  rintro _ ⟨x, _, m, _, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, h]
  exact Submodule.add_mem _ (mem _ _) (mem _ _)

/-- The induced operator sends the class of `m` to the class of `D m`. -/
def currentDescent (D : M →ₗ[R] M) (δ : L → L)
    (h : ∀ x : L, ∀ m : M, D ⁅x,m⁆ = ⁅x,D m⁆ + ⁅δ x,m⁆) :
    Module.End R (CurrentCoinvariants R L M) :=
  (currentRelations R L M).mapQ _ D (preserves_currentRelations R L M D δ h)

/-- Two lifts differing by a scalar and terms in the current relations
define the same projective operator on coinvariants (BK 7.4.8). -/
theorem currentDescent_sub (D E : M →ₗ[R] M) (δ ε : L → L)
    (hd : ∀ x : L, ∀ m : M, D ⁅x,m⁆ = ⁅x,D m⁆ + ⁅δ x,m⁆)
    (he : ∀ x : L, ∀ m : M, E ⁅x,m⁆ = ⁅x,E m⁆ + ⁅ε x,m⁆)
    (c : R) (diff : ∀ m, D m - E m - c • m ∈ currentRelations R L M) :
    currentDescent R L M D δ hd - currentDescent R L M E ε he = c • LinearMap.id := by
  apply LinearMap.ext
  intro v
  obtain ⟨m, rfl⟩ := (currentRelations R L M).mkQ_surjective v
  have h := (Submodule.Quotient.mk_eq_zero (currentRelations R L M)).mpr (diff m)
  change (currentRelations R L M).mkQ (D m - E m - c • m) = 0 at h
  rw [map_sub, map_sub, map_smul, sub_eq_zero] at h
  exact h

end CatLib.ConformalBlocks
