/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:33:52 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Restriction
public import CatLib.TwoCategory.Structural.Rigidity.Formal
public import CatLib.TensorCategory.Extension.CorrectionTorsor

/-! # The symmetry group of a scalar pointed skeleton

Normal scalar-preserving monoidal self-biequivalences, modulo
tensorator modifications. Composition gives a group whose degree image
is the stabilizer of the fourth class and whose kernel is ordinary
third cohomology. This is the automorphism group of the input to a
graded extension problem. Computing its entire Brauer–Picard space
would also require invertible bimodule 2-categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural
open Pointed Pointed.Pentagon
set_option backward.isDefEq.respectTransparency false
universe u
variable {G A : Type u} [Group G] [CommGroup A]

/-- A class over a specified permutation of the tensor degrees. -/
structure Symmetry (M : Model G A) where
  perm : MulAut G
  cell : Quotient (changeSetoid M M perm.toMonoidHom)

namespace Symmetry
variable {M : Model G A} {e d : MulAut G}

/-- The class of the monoidal biequivalence given by a degree
automorphism and a compatible unital comparison. -/
def ofGauge (e : MulAut G) (F : Gauge M M e.toMonoidHom) : Symmetry M :=
  ⟨e, Quotient.mk _ F⟩

theorem comp_congr {F K : Gauge M M e.toMonoidHom} {L T : Gauge M M d.toMonoidHom}
    (x : Nonempty (Change F K)) (y : Nonempty (Change L T)) :
    Nonempty (Change (L.comp F) (T.comp K)) := by
  obtain ⟨j,hj⟩ := (change_iff F K).mp x
  obtain ⟨l,hl⟩ := (change_iff L T).mp y
  apply (change_iff _ _).mpr
  refine ⟨fun a b => l a b * j (d a) (d b), fun a b c => ?_⟩
  rw [Gauge.comp_scalar, Gauge.comp_scalar, hl, hj]
  simp only [associatorCoboundary, MulEquiv.coe_toMonoidHom, map_mul, div_eq_mul_inv, mul_inv]
  ac_rfl

instance : Mul (Symmetry M) where
  mul x y := ⟨x.perm * y.perm, Quotient.map₂ (fun F L => L.comp F)
    (fun _ _ h _ _ k => comp_congr h k) x.cell y.cell⟩

instance : One (Symmetry M) := ⟨ofGauge 1 (Gauge.identity M)⟩

theorem mul_gauge (F : Gauge M M e.toMonoidHom) (L : Gauge M M d.toMonoidHom) :
    ofGauge e F * ofGauge d L = ofGauge (e*d) (L.comp F) := rfl

theorem eq_gauge (h : e = d) (F : Gauge M M e.toMonoidHom) (K : Gauge M M d.toMonoidHom)
    (w : F.iso.scalar = K.iso.scalar) : ofGauge e F = ofGauge d K := by
  subst d
  rw [Gauge.ext_scalar w]

theorem casesOnGauge {p : Symmetry M → Prop}
    (f : ∀ e : MulAut G, ∀ F : Gauge M M e.toMonoidHom, p (ofGauge e F))
    (x : Symmetry M) : p x := by
  obtain ⟨e,c⟩ := x
  exact Quotient.inductionOn c (f e)

theorem exists_inv (x : Symmetry M) : ∃ y : Symmetry M, y * x = 1 := by
  induction x using casesOnGauge with
  | _ e F =>
    refine ⟨ofGauge e⁻¹ F.inverse, eq_gauge (inv_mul_cancel e) _ _ ?_⟩
    change (F.comp F.inverse).iso.scalar = (Gauge.identity M).iso.scalar
    rw [← Gauge.comp_inverse F, Gauge.reindex_scalar]

instance : Group (Symmetry M) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec
  one_mul x := by
    induction x using casesOnGauge with
    | _ e F =>
      apply eq_gauge (one_mul e)
      funext a b c
      exact mul_one _
  mul_one x := by
    induction x using casesOnGauge with
    | _ e F =>
      apply eq_gauge (mul_one e)
      funext a b c
      exact one_mul _
  mul_assoc x y z := by
    induction x using casesOnGauge with
    | _ e F =>
      induction y using casesOnGauge with
      | _ d K =>
        induction z using casesOnGauge with
        | _ i L =>
          apply eq_gauge (mul_assoc e d i)
          funext a b c
          exact (mul_assoc _ _ _).symm

variable (M)

/-- Effect on the vertices of the pointed skeleton. -/
def degree : Symmetry M →* MulAut G where
  toFun x := x.perm
  map_one' := rfl
  map_mul' _ _ := rfl

theorem mem_range (e : MulAut G) :
    e ∈ (degree M).range ↔
      Rigidity.restriction A e.toMonoidHom M.cocycle.cohomologyClass =
        M.cocycle.cohomologyClass := by
  rw [Rigidity.restriction_apply, eq_comm, ← gauge_iff M M]
  constructor
  · rintro ⟨⟨d,c⟩,rfl⟩
    exact ⟨c.out⟩
  · rintro ⟨F⟩
    exact ⟨ofGauge e F,rfl⟩

/-- Forgetting that the degree is the identity gives a bijection
onto the kernel. -/
def identityFibre : Quotient (changeSetoid M M (MonoidHom.id G)) ≃ (degree M).ker := by
  let f : Quotient (changeSetoid M M (MonoidHom.id G)) → (degree M).ker :=
    fun x => ⟨⟨1,x⟩,rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have eq : (⟨1,x⟩ : Symmetry M) = ⟨1,y⟩ := congrArg Subtype.val h
    cases eq
    rfl
  · rintro ⟨⟨e,c⟩,he⟩
    change e = 1 at he
    subst e
    exact ⟨c,rfl⟩

/-- Exact kernel computation, including the group law. -/
def kernel : (degree M).ker ≃*
    Multiplicative (groupCohomology (trivialAssociatorCoefficients G A) 3) where
  toEquiv := ((identityFibre M).symm.trans (liftClasses (Gauge.identity M))).trans
    Multiplicative.ofAdd
  map_mul' x y := by
    obtain ⟨x,rfl⟩ := (identityFibre M).surjective x
    obtain ⟨y,rfl⟩ := (identityFibre M).surjective y
    induction x using Quotient.inductionOn with
    | _ F =>
      induction y using Quotient.inductionOn with
      | _ K =>
        have h : identityFibre M (Quotient.mk _ F) * identityFibre M (Quotient.mk _ K) =
            identityFibre M (Quotient.mk _ (K.comp F)) := rfl
        let φ := liftClasses (Gauge.identity M)
        let z (F : Gauge M M (MonoidHom.id G)) := identityFibre M (Quotient.mk _ F)
        change Multiplicative.ofAdd (φ ((identityFibre M).symm (z F * z K))) =
          Multiplicative.ofAdd (φ ((identityFibre M).symm (z F))) *
          Multiplicative.ofAdd (φ ((identityFibre M).symm (z K)))
        simp only [z, h, Equiv.symm_apply_apply]
        apply Multiplicative.toAdd.injective
        change ((K.comp F).ratio_cocycle (Gauge.identity M)).cohomologyClass =
          (F.ratio_cocycle (Gauge.identity M)).cohomologyClass +
          (K.ratio_cocycle (Gauge.identity M)).cohomologyClass
        apply IsAssociatorCocycle.cohomologyClass_mul
        funext a b c
        change K.iso.scalar a b c * F.iso.scalar a b c / 1 =
          F.iso.scalar a b c / 1 * (K.iso.scalar a b c / 1)
        simp [mul_comm]

theorem order :
    Nat.card (Symmetry M) = Nat.card (groupCohomology (trivialAssociatorCoefficients G A) 3) *
      Nat.card (degree M).range := by
  rw [← Subgroup.card_ker_mul_card_range (degree M), Nat.card_congr (kernel M).toEquiv]
  rfl

/-- The whole group is finite for finite degrees over an algebraically
closed field. The coefficient group itself can be infinite. -/
theorem finite {k : Type u} [Field k] [IsAlgClosed k] [Finite G] (N : Model G kˣ) :
    Finite (Symmetry N) := by
  let := finite_associator_cohomology G k
  let : Finite (MulAut G) := Finite.of_injective (fun e : MulAut G => (e : G → G))
    DFunLike.coe_injective
  apply Nat.finite_of_card_ne_zero
  rw [order N]
  exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne'

section Reduction
open Rigidity
variable [Fintype G] {B : Type u} [CommGroup B] {f : A →* B}

/-- Lifting roots gives a group isomorphism on self-equivalences. This
uses ordinary coefficient reduction on both the degree and kernel fibres. -/
def reduction (surj : Function.Surjective f) (root : LiftsPowerRoots f (Fintype.card G)) :
    Symmetry M ≃* Symmetry (mapModel f M) where
  toFun x := ⟨x.perm, reductionEquiv M M x.perm.toMonoidHom surj root x.cell⟩
  invFun x := ⟨x.perm, (reductionEquiv M M x.perm.toMonoidHom surj root).symm x.cell⟩
  left_inv := by rintro ⟨e,c⟩; simp
  right_inv := by rintro ⟨e,c⟩; simp
  map_mul' x y := by
    induction x using casesOnGauge with
    | _ e F =>
      induction y using casesOnGauge with
      | _ d K =>
        refine eq_gauge (M := mapModel f M) (rfl : e*d = e*d)
          (mapGauge f (K.comp F)) ((mapGauge f K).comp (mapGauge f F)) ?_
        funext a b c
        exact map_mul f _ _

end Reduction

/-- In particular, the group of symmetries specializes isomorphically
to the closed fibre, with exactly the same degree automorphisms. -/
def formal {k : Type u} [Field k] [CharZero k] [Finite G] (X : Model G (PowerSeries k)ˣ) :
    Symmetry X ≃* Symmetry (Rigidity.mapModel (Rigidity.residue k) X) := by
  let := Fintype.ofFinite G
  exact reduction X (Rigidity.surj_residue k)
    (Rigidity.series_roots (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))

@[simp] theorem formal_degree {k : Type u} [Field k] [CharZero k] [Finite G]
    (X : Model G (PowerSeries k)ˣ) (x : Symmetry X) :
    degree _ (formal X x) = degree X x := rfl

end Symmetry
end CatLib.TwoCategory.Structural
