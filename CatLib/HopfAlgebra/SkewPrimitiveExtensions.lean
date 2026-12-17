/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:59:53 +08:00
-/
module

public import CatLib.HopfAlgebra.SkewPrimitive

/-! # Isomorphism classes of extensions with grouplike ends (EGNO 1.9.12)

We quotient short exact sequences by comodule isomorphisms that are the
identity on both ends. The resulting set is canonically in bijection with
the quotient of the space of skew primitives by the line of trivial ones.
The classification does not require a choice of lift in its statement.
-/

@[expose] public section
noncomputable section
namespace CatLib.GrouplikeExtension
open Coalgebra (skewPrimitive)
open TensorProduct

variable {k : Type*} [Field k] {A : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]
    (g h : GroupLike k A)

/-- The trivial skew primitives. Taking the preimage of the span avoids
special treatment of the case `g = h`, when this subspace is zero. -/
def trivialLine : Submodule k (skewPrimitive k g.val h.val) :=
  (k ∙ (g.val - h.val)).comap (skewPrimitive k g.val h.val).subtype

/-- The quotient on the left side of EGNO 1.9.12. -/
abbrev Parameters := (skewPrimitive k g.val h.val) ⧸ trivialLine g h

variable {g h} (E : GrouplikeExtension g h)

/-- A lift gives a parameter in the quotient of skew primitives. -/
def classAt (v : E.V) (hv : E.p v = 1) : Parameters g h :=
  Submodule.Quotient.mk ⟨E.coefficient v hv, E.isSkewPrimitive_coefficient v hv⟩

theorem classAt_eq_iff (v : E.V) (hv : E.p v = 1) (F : GrouplikeExtension g h)
    (w : F.V) (hw : F.p w = 1) :
    E.classAt v hv = F.classAt w hw ↔
      ∃ c : k, c • (g.val - h.val) = E.coefficient v hv - F.coefficient w hw := by
  rw [classAt, classAt, Submodule.Quotient.eq, trivialLine, Submodule.mem_comap,
    Submodule.mem_span_singleton]
  rfl

/-- The class of an exact sequence, computed using any lift of `1`. -/
def classOf : Parameters g h := E.classAt (E.surj 1).choose (E.surj 1).choose_spec

theorem classAt_eq_classOf (v : E.V) (hv : E.p v = 1) : E.classAt v hv = E.classOf := by
  let w := (E.surj 1).choose
  have hw : E.p w = 1 := (E.surj 1).choose_spec
  obtain ⟨c, hc⟩ := (E.exact (v - w)).mp (by rw [map_sub, hv, hw, sub_self])
  have eq : v = w + E.i c := by rw [hc]; abel
  subst v
  apply (E.classAt_eq_iff _ _ E w hw).mpr
  exact ⟨c, by rw [E.coefficient_change w hw]; abel⟩

/-- Isomorphism of short exact sequences fixing both endpoint comodules. -/
def Equivalent (F : GrouplikeExtension g h) : Prop :=
  ∃ e : E.V ≃ₗ[k] F.V, (∀ a, e (E.i a) = F.i a) ∧ (∀ z, F.p (e z) = E.p z) ∧
    ∀ z, F.ρ.coact (e z) = e.toLinearMap.rTensor A (E.ρ.coact z)

/-- If adapted bases give the same coefficient, the change of basis is a
comodule isomorphism inducing the identity on both the subobject and quotient. -/
theorem equivalent_of_coefficient_eq (F : GrouplikeExtension g h)
    (v : E.V) (hv : E.p v = 1) (w : F.V) (hw : F.p w = 1)
    (eq : E.coefficient v hv = F.coefficient w hw) : E.Equivalent F := by
  let e := (E.coordinates v hv).trans (F.coordinates w hw).symm
  have ei (a : k) : e (E.i a) = F.i a := by simp [e, coordinates_symm_apply]
  have ev : e v = w := by simp [e, coordinates_symm_apply]
  refine ⟨e, ei, ?_, ?_⟩
  · intro z
    simp [e, coordinates_symm_apply, hw]
  · intro z
    have hzv : F.ρ.coact (e v) = e.toLinearMap.rTensor A (E.ρ.coact v) := by
      simp [ev, E.coact_lift v hv, F.coact_lift w hw, ei, eq]
    have hrep := E.coordinates_symm_apply v hv (E.coordinates v hv z)
    rw [LinearEquiv.symm_apply_apply] at hrep
    rw [hrep]
    simp only [map_add, map_smul, hzv, ei, E.coact_i, F.coact_i, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe]

/-- Exact sequences are isomorphic over their endpoints exactly when their
skew primitives determine the same class modulo the trivial line. -/
theorem equivalent_iff_classOf_eq (F : GrouplikeExtension g h) :
    E.Equivalent F ↔ E.classOf = F.classOf := by
  obtain ⟨v, hv⟩ := E.surj 1
  constructor
  · rintro ⟨e, ei, ep, colin⟩
    have he : F.p (e v) = 1 := (ep v).trans hv
    have eq : F.coefficient (e v) he = E.coefficient v hv := by
      apply F.coefficient_eq_of_coact
      rw [colin, E.coact_lift v hv, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      simp [ei]
    rw [← E.classAt_eq_classOf v hv, ← F.classAt_eq_classOf _ he, classAt_eq_iff]
    exact ⟨0, by rw [eq, sub_self, zero_smul]⟩
  · intro eq
    obtain ⟨w, hw⟩ := F.surj 1
    rw [← E.classAt_eq_classOf v hv, ← F.classAt_eq_classOf w hw, classAt_eq_iff] at eq
    obtain ⟨c, hc⟩ := eq
    apply E.equivalent_of_coefficient_eq F v hv (w + F.i c) (by simp [hw])
    rw [F.coefficient_change w hw, hc]
    abel

theorem classOf_ofSkewPrimitive (x : skewPrimitive k g.val h.val) :
    (ofSkewPrimitive x).classOf = (Submodule.Quotient.mk x : Parameters g h) := by
  let M := ofSkewPrimitive x
  let v : M.V := ((0, 1) : k × k)
  have hv : M.p v = 1 := rfl
  have eq : M.coefficient v hv = x.val := by
    apply M.coefficient_eq_of_coact
    change matrix x (0, 1) = ((1, 0) : k × k) ⊗ₜ[k] x.val + ((0, 1) : k × k) ⊗ₜ[k] h.val
    simp [matrix]
  rw [← M.classAt_eq_classOf v hv, classAt]
  exact congrArg (Submodule.Quotient.mk (p := trivialLine g h)) (Subtype.ext eq)

variable (g h)

/-- The relation on short exact sequences is isomorphism fixing both ends. -/
def extensionSetoid : Setoid (GrouplikeExtension g h) where
  r := Equivalent
  iseqv := by
    refine ⟨fun E => ?_, fun {E F} h => ?_, fun {E F G} h h' => ?_⟩
    · exact (E.equivalent_iff_classOf_eq E).mpr rfl
    · exact (F.equivalent_iff_classOf_eq E).mpr ((E.equivalent_iff_classOf_eq F).mp h).symm
    · exact (E.equivalent_iff_classOf_eq G).mpr
        (((E.equivalent_iff_classOf_eq F).mp h).trans ((F.equivalent_iff_classOf_eq G).mp h'))

/-- EGNO 1.9.12, the classification of extensions as a set. The equivalence
uses actual comodule isomorphisms of extensions. It does not identify the
Baer sum with addition or invoke the derived-category definition of Ext. -/
def extensionClassEquiv : Quotient (extensionSetoid g h) ≃ Parameters g h := by
  let f : Quotient (extensionSetoid g h) → Parameters g h :=
    Quotient.lift classOf (fun E F eq => (E.equivalent_iff_classOf_eq F).mp eq)
  apply Equiv.ofBijective f
  constructor
  · intro X Y
    induction X using Quotient.inductionOn with
    | _ E =>
      induction Y using Quotient.inductionOn with
      | _ F => exact fun eq => Quotient.sound ((E.equivalent_iff_classOf_eq F).mpr eq)
  · intro t
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    exact ⟨Quotient.mk _ (ofSkewPrimitive x), classOf_ofSkewPrimitive x⟩

end CatLib.GrouplikeExtension
