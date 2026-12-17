/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:47:07 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Cover.Block
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso

/-! # The linear category underlying the diagonal module

The functor to the neutral fibre takes multiplicities against the
simple modules indexed by the kernel. Under this equivalence
the line of degree `(a,b)` acts on the simple of degree `n` by
`n ↦ a n b⁻¹`. We compute the images of the actual simple objects
and their translates. This does not require a tensor on the completed
graded bicategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
universe u

namespace Pointed.Rep
open GradedVec.SubgroupAlgebra
variable {G k : Type u} [Group G] [Field k] [Finite G] [IsAlgClosed k] [CharZero k]
    {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
    (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "I" => induce hω H ψ hψ

omit [Finite G] in
private theorem cast_mk {L : Type*} {S T : Subgroup G} (q : S = T)
    (e : (G ⧸ S) ≃ L) (x : G) :
    (show (G ⧸ T) ≃ L from by rw [q] at e; exact e) (QuotientGroup.mk x) =
      e (QuotientGroup.mk x) := by
  subst T
  rfl

/-- The specific coset equivalence sends a coset to the translate
of the regular right module by its representative. -/
theorem cosets_mk (x : G) :
    letI := TwistedGradedVec.simpleAction ω hω (I).carrier
    cosets hω H ψ hψ (QuotientGroup.mk x) = x • basepoint hω H ψ hψ := by
  let := TwistedGradedVec.simpleAction ω hω (I).carrier
  let (m : I) : (actionRight (TwistedGradedVec ω hω) m).Additive :=
    Functor.additive_of_preserves_binary_products _
  let e := TwistedGradedVec.cosetSimpleEquiv ω hω (I).semisimple
    (semisimple_indecomposable hω H ψ hψ).2 (basepoint hω H ψ hψ)
  exact cast_mk (stabilizer hω H ψ hψ) e x

end Pointed.Rep

namespace Structural.Resolution
open Pointed
variable {G k : Type u} [Group G] [Field k] {π : G → G → G → G → kˣ} (R : Resolution π)

/-- A pair of lifts of the same degree acts on the kernel by
multiplication on either side. -/
def shift (x : R.pairs) (n : R.p.ker) : R.p.ker :=
  ⟨x.val.1 * n.val * x.val.2⁻¹, by
    change R.p _ = 1
    rw [map_mul, map_mul, map_inv, show R.p n.val = 1 from n.property, mul_one,
      show R.p x.val.1 = R.p x.val.2 from x.property, mul_inv_cancel]⟩

def leftLift (n : R.p.ker) : R.pairs :=
  ⟨(n.val,1), n.property.trans (map_one R.p).symm⟩

theorem shifted_coset (x : R.pairs) (n : R.p.ker) :
    (QuotientGroup.mk (x * R.leftLift n) : (↥R.pairs) ⧸ R.diagonal) =
      R.kernelCosets (R.shift x n) := by
  apply QuotientGroup.eq.mpr
  change (x.val.1 * n.val)⁻¹ * (x.val.1 * n.val * x.val.2⁻¹) = (x.val.2 * 1)⁻¹ * 1
  rw [inv_mul_cancel_left, mul_one, mul_one]

variable [IsAlgClosed k] [CharZero k]

theorem shift_label (x : R.pairs) (n : R.p.ker) :
    letI := TwistedGradedVec.simpleAction R.ratio R.ratio_cocycle R.base.carrier
    x • R.labels n = R.labels (R.shift x n) := by
  let := TwistedGradedVec.simpleAction R.ratio R.ratio_cocycle R.base.carrier
  change x • Rep.cosets _ _ _ R.diagonal_product (QuotientGroup.mk (R.leftLift n)) =
    Rep.cosets _ _ _ R.diagonal_product (R.kernelCosets (R.shift x n))
  rw [← R.shifted_coset, Rep.cosets_mk, Rep.cosets_mk, mul_smul]

/-- Multiplicity spaces at the diagonal simples give an equivalence
onto the whole category of kernel-graded vector spaces. -/
def neutralLinear : R.base.carrier ≌ GradedVec k R.p.ker :=
  SimpleClass.gradedEquivalence R.labels (split_of_isAlgClosed R.base.carrier k)
    R.base.semisimple

instance neutralLinearMap : R.neutralLinear.functor.Linear k :=
  inferInstanceAs ((SimpleClass.multiplicities R.labels).Linear k)

instance neutralAdditive : R.neutralLinear.functor.Additive :=
  inferInstanceAs (SimpleClass.multiplicities (k := k) R.labels).Additive

def diagonalSpace : TwoVect.{u,u+1} k :=
  R.base.toTwoVect

/-- The diagonal module, after forgetting the action, is equivalent
in 2Vect to the fibre of the graded generator over one. -/
def neutralEquivalence : Bicategory.Equivalence R.diagonalSpace (R.graded.obj 1) :=
  @TwoVect.ofEquivalence _ _ R.diagonalSpace (R.graded.obj 1) R.neutralLinear
    R.neutralAdditive R.neutralLinearMap

def neutralLine (n : R.p.ker) :
    R.neutralLinear.functor.obj (R.labels n).rep ≅ GradedVec.line k n :=
  SimpleClass.multiplicitiesRepIso R.labels (split_of_isAlgClosed R.base.carrier k) n

/-- Compute the image of a translated diagonal simple, including its
linear isomorphism to the prescribed homogeneous line. -/
def translatedLine (x : R.pairs) (n : R.p.ker) :
    R.neutralLinear.functor.obj
      (TwistedGradedVec.homogeneousLine R.ratio R.ratio_cocycle x ⊙ₗ (R.labels n).rep) ≅
      GradedVec.line k (R.shift x n) := by
  let := TwistedGradedVec.simpleAction R.ratio R.ratio_cocycle R.base.carrier
  refine R.neutralLinear.functor.mapIso
    (TwistedGradedVec.simpleActionRep _ _ _ x (R.labels n)).symm ≪≫ ?_
  rw [R.shift_label]
  exact R.neutralLine _

/-- Permutation of homogeneous coordinates induced by the left and
right lifts. -/
def shiftPerm (x : R.pairs) : Equiv.Perm R.p.ker where
  toFun := R.shift x
  invFun := R.shift x⁻¹
  left_inv n := by
    apply Subtype.ext
    simp [shift, mul_assoc]
  right_inv n := by
    apply Subtype.ext
    simp [shift, mul_assoc]

omit [IsAlgClosed k] [CharZero k] in
/-- The permutations compose in the same order as the action functors. -/
def permutation : R.pairs →* Equiv.Perm R.p.ker where
  toFun := R.shiftPerm
  map_one' := by
    ext n
    change (1 : R.E) * n.val * (1 : R.E)⁻¹ = n.val
    simp
  map_mul' x y := by
    ext n
    change (x.val.1 * y.val.1) * n.val * (x.val.2 * y.val.2)⁻¹ =
      x.val.1 * (y.val.1 * n.val * y.val.2⁻¹) * x.val.2⁻¹
    simp [mul_assoc]

omit [IsAlgClosed k] [CharZero k] in
/-- The elements fixing every label are precisely the diagonal pairs
whose common entry centralizes the kernel of the covering map. -/
theorem permutation_kernel (x : R.pairs) :
    x ∈ R.permutation.ker ↔ x ∈ R.diagonal ∧ ∀ n : R.p.ker, Commute x.val.1 n.val := by
  change R.permutation x = 1 ↔ x.val.1 = x.val.2 ∧ _
  constructor
  · intro h
    have fixes (n : R.p.ker) : x.val.1 * n.val * x.val.2⁻¹ = n.val :=
      congrArg Subtype.val (Equiv.ext_iff.mp h n)
    have e : x.val.1 = x.val.2 := mul_inv_eq_one.mp (by simpa using fixes 1)
    exact ⟨e,fun n => by
      change x.val.1 * n.val = n.val * x.val.1
      simpa only [← e] using (mul_inv_eq_iff_eq_mul.mp (fixes n))⟩
  · rintro ⟨e,h⟩
    ext n
    change x.val.1 * n.val * x.val.2⁻¹ = n.val
    rw [← e, (h n).eq, mul_inv_cancel_right]

/-- The image of the action functor on every object and every morphism
is computed by permuting the multiplicity spaces. The degree `m`
coordinate after acting by `x` is the old coordinate at `x⁻¹ • m`. -/
def translation (x : R.pairs) :
    actionLeft R.base.carrier (TwistedGradedVec.homogeneousLine R.ratio R.ratio_cocycle x) ⋙
      R.neutralLinear.functor ≅
    SimpleClass.multiplicities (k := k) ((R.shiftPerm x).symm.trans R.labels) := by
  apply Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed R.base.carrier k)
    R.base.semisimple
  intro i
  let n := R.labels.symm i
  have hi : R.labels n = i := R.labels.apply_symm_apply i
  rw [← hi]
  refine R.translatedLine x n ≪≫ Iso.symm ?_
  let e := (R.shiftPerm x).symm.trans R.labels
  have h : R.labels n = e (R.shift x n) :=
    congrArg R.labels ((R.shiftPerm x).symm_apply_apply n).symm
  rw [h]
  exact SimpleClass.multiplicitiesRepIso e (split_of_isAlgClosed R.base.carrier k) _

/-- Detect triviality of the underlying linear action functor by the
diagonal centralizer condition. This asks for a natural isomorphism for
one element, with no simultaneous choice of such isomorphisms. -/
theorem trivial_action_iff (x : R.pairs) :
    Nonempty (actionLeft R.base.carrier
      (TwistedGradedVec.homogeneousLine R.ratio R.ratio_cocycle x) ≅ 𝟭 R.base.carrier) ↔
        x ∈ R.diagonal ∧ ∀ n : R.p.ker, Commute x.val.1 n.val := by
  rw [← R.permutation_kernel]
  let := TwistedGradedVec.simpleAction R.ratio R.ratio_cocycle R.base.carrier
  constructor
  · rintro ⟨q⟩
    change R.permutation x = 1
    apply Equiv.ext
    intro n
    change R.shift x n = n
    apply R.labels.injective
    rw [← R.shift_label]
    let e : (x • R.labels n).rep ≅ (R.labels n).rep :=
      TwistedGradedVec.simpleActionRep R.ratio R.ratio_cocycle R.base.carrier x
        (R.labels n) ≪≫ q.app (R.labels n).rep
    simpa using SimpleClass.of_eq_iff.mpr ⟨e⟩
  · intro h
    change R.permutation x = 1 at h
    have fixes (i : SimpleClass R.base) : x • i = i := by
      obtain ⟨n,rfl⟩ := R.labels.surjective i
      exact (R.shift_label x n).trans (congrArg R.labels (Equiv.ext_iff.mp h n))
    refine ⟨Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed R.base.carrier k)
      R.base.semisimple _ _ (fun i => ?_)⟩
    exact (TwistedGradedVec.simpleActionRep R.ratio R.ratio_cocycle R.base.carrier x i).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (fixes i))

end Structural.Resolution
end CatLib.TwoCategory
