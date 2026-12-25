/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:40:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Cohomology


/-! # The Amitsur complex of a commutative algebra

Use all units of the actual tensor powers R^(n+1). No faithful
flatness or finiteness is required for the comparison of complexes.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {n : ℕ}
open CatLib.Cosimplicial SimplexCategory Simplicial
local notation "F" => 𝟭 (Modules k R)

namespace Amitsur

theorem power_comm (p q : power k R n) : p * q = q * p := by
  induction n with
  | zero => exact mul_comm (show R from p) (show R from q)
  | succ n ih =>
    induction p using tensor_induction with
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | pure a p =>
      induction q using tensor_induction with
      | add x y hx hy => rw [mul_add, add_mul, hx, hy]
      | pure b q => rw [join_mul, join_mul, mul_comm a b, ih p q]

local instance : CommRing (power k R n) where
  mul_comm := power_comm

variable (k R)

/-- In the commutative case every tensor is central. -/
def full (n : ℕ) : centre k R n ≃ₐ[k] power k R n :=
  AlgEquiv.ofBijective (centre k R n).val
    ⟨Subtype.val_injective, fun x => ⟨⟨x, Subalgebra.mem_center_iff.mpr
      (fun y => power_comm y x)⟩, rfl⟩⟩

/-- Ordered multiplication of labels is now a homomorphism on all tensors. -/
def map {m : ℕ} (f : Fin (n+1) →o Fin (m+1)) :
    power k R n →ₐ[k] power k R m :=
  (full k R m).toAlgHom.comp ((centreMap k R f).comp (full k R n).symm.toAlgHom)

variable {k R} {m l : ℕ}

theorem map_apply (f : Fin (n+1) →o Fin (m+1)) (p : power k R n) :
    map k R f p = push k R f p := by
  have h := centreMap_val f ((full k R n).symm p)
  change _ = push k R f (full k R n ((full k R n).symm p)) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h

theorem map_id (x : power k R n) : map k R OrderHom.id x = x := by
  rw [map_apply]
  exact push_id x

theorem map_comp (f : Fin (n+1) →o Fin (m+1)) (g : Fin (m+1) →o Fin (l+1))
    (x : power k R n) : map k R (g.comp f) x = map k R g (map k R f x) := by
  unfold map
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, centreMap_comp]

variable (k R)

/-- The cosimplicial group of units in the Amitsur complex. -/
def units : CosimplicialObject CommGrpCat.{u} where
  obj I := CommGrpCat.of (power k R I.len)ˣ
  map f := CommGrpCat.ofHom (Units.map (map k R f.toOrderHom).toMonoidHom)
  map_id _ := CommGrpCat.hom_ext (MonoidHom.ext fun x => Units.ext (map_id x.val))
  map_comp f g := CommGrpCat.hom_ext (MonoidHom.ext fun x =>
    Units.ext (map_comp f.toOrderHom g.toOrderHom x.val))

/-- The Amitsur complex with coefficients in the multiplicative group. -/
abbrev complex := Cosimplicial.Abelian.complex (units k R)

/-- Amitsur cohomology. -/
abbrev H (n : ℕ) := (complex k R).homology n

theorem face (i : Fin (n+2)) (x : (power k R n)ˣ) :
    ((units k R).δ i x : (power k R (n+1))ˣ).val = insertAlg k R i x.val :=
  map_apply (δ i).toOrderHom x.val

theorem degeneracy (i : Fin (n+1)) (x : (power k R (n+1))ˣ) :
    ((units k R).σ i x : (power k R n)ˣ).val = combine k R i x.val :=
  map_apply (σ i).toOrderHom x.val


/-- Forget the centrality proof degreewise. -/
def forgetCentre :
    GroupIso (Cosimplicial.Abelian.group (centralUnits k R))
      (Cosimplicial.Abelian.group (units k R)) where
  app I := Units.mapEquiv (full k R I.len).toMulEquiv
  natural f x := Units.ext ((map_apply f.toOrderHom x.val.val).trans
    (centreMap_val f.toOrderHom x.val).symm)

/-- The cosimplicial group of tensor automorphisms is the Amitsur group. -/
def groupComparison :
    GroupIso (TensorNerve.powerGroup (F)) (Cosimplicial.Abelian.group (units k R)) :=
  (powerUnits k R).symm.trans (forgetCentre k R)

def zeroEquiv : hZero k R ≃* Multiplicative (H k R 0) :=
  ((groupComparison k R).cycleSubgroup (powerCommutative k R 0)
    (Cosimplicial.Abelian.commutative _ 0) (le_refl _) (le_refl _)).trans
      (Cosimplicial.Abelian.zeroEquiv _)

/-- Tensor cohomology of bimodules over a commutative algebra is
Amitsur cohomology in all positive degrees. -/
def cohomologyEquiv (n : ℕ) : hSucc k R n ≃* Multiplicative (H k R (n+1)) :=
  ((groupComparison k R).quotient (powerCommutative k R (n+1))
    (Cosimplicial.Abelian.commutative _ (n+1)) (le_refl _) (le_refl _)).trans
      (Cosimplicial.Abelian.cohomologyEquiv _ n)

end Amitsur

end CatLib.BimodulePowers
