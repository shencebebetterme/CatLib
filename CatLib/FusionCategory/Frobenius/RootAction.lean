/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:20:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GenericRoots

/-! # The permutation action of the Galois group on the generic roots

Every field-valued point above the open yields a distinct tuple.
Consequently the action on roots kills the point stabilizers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {k L : Type} [Field k] [Field L]
namespace RootFrame

variable {P : NormalExtension (Base w k)} (Y : RootFrame P)

theorem encode_at {S : Type} [CommRing S] [Nontrivial S] (u : P.S →+* S) :
    encode w (u ∘ Y.root) = u ∘ algebraMap (Base w k) P.S ∘ X := by
  rw [encode_map,Y.coefficients]

theorem distinct_at (u : P.S →+* L) (nz : u (algebraMap _ _ (divisor w k)) ≠ 0) :
    Function.Injective (u ∘ Y.root) := by
  let f := u.comp (algebraMap (Base w k) P.S)
  let := (f.comp C).toAlgebra
  have e : (aeval (R := k) (f ∘ X)).toRingHom = f := by
    apply ringHom_ext
    · intro a
      change aeval _ (C a) = _
      rw [aeval_C]
      rfl
    exact aeval_X _
  apply (distinct w _ (k := k)).mp
  rw [Y.encode_at]
  exact fun h => nz ((DFunLike.congr_fun e _).symm.trans h)

theorem perm_exists (g : P.G) :
    ∃ σ : Equiv.Perm (Fin n), w ∘ σ = w ∧ ∀ i, Y.root (σ i) = g • Y.root i := by
  let j := algebraMap P.S (FractionRing P.S)
  let k := j.comp (MulSemiringAction.toRingHom P.G P.S g)
  have inj : Function.Injective (k ∘ Y.root) :=
    (IsFractionRing.injective _ _).comp ((MulAction.injective g).comp Y.injective)
  have e : encode w (j ∘ Y.root) = encode w (k ∘ Y.root) := by
    rw [Y.encode_at,Y.encode_at]
    funext i
    exact congrArg j (P.base g _).symm
  obtain ⟨σ,s,h⟩ := (orbit w inj).mp e
  exact ⟨σ,s,fun i => IsFractionRing.injective P.S (FractionRing P.S) (congrFun h i)⟩

def perm : P.G →* Equiv.Perm (Fin n) where
  toFun g := (Y.perm_exists g).choose
  map_one' := by
    refine Equiv.ext fun i => ?_
    apply Y.injective
    rw [(Y.perm_exists 1).choose_spec.2,one_smul]
    rfl
  map_mul' g h := by
    refine Equiv.ext fun i => ?_
    apply Y.injective
    rw [(Y.perm_exists (g*h)).choose_spec.2,Equiv.Perm.mul_apply,
      (Y.perm_exists g).choose_spec.2,(Y.perm_exists h).choose_spec.2,mul_smul]

theorem colors (g : P.G) : w ∘ Y.perm g = w := (Y.perm_exists g).choose_spec.1

theorem act (g : P.G) (i : Fin n) : Y.root (Y.perm g i) = g • Y.root i :=
  (Y.perm_exists g).choose_spec.2 i

theorem unramified : P.Unramified (divisor w k) Y.perm := by
  rintro g ⟨L,f,u,nz,a⟩
  refine Equiv.ext fun i => ?_
  apply Y.distinct_at u nz
  rw [Function.comp_apply,Y.act,a]
  rfl

theorem open_kernel : IsOpen (Y.perm.ker : Set P.G) := by
  have e : (Y.perm.ker : Set P.G) = {g | ∀ i, g • Y.root i = Y.root i} := by
    ext g
    constructor
    · intro h i
      rw [← Y.act,show Y.perm g = 1 from h]
      rfl
    intro h
    apply MonoidHom.mem_ker.mpr
    refine Equiv.ext fun i => ?_
    exact Y.injective ((Y.act g i).trans (h i))
  rw [e,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (P.locally (Y.root i)).isOpen_fiber _

end RootFrame
end CatLib.Frobenius.External.Companion.ColoredCoordinates
