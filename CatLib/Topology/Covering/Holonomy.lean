/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R578.
-/
module

public import CatLib.Topology.Covering.PrincipalBundle
public import CatLib.Topology.Covering.Monodromy
public import CatLib.Topology.Covering.Transport
public import CatLib.GroupTheory.OrbitMass
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Endomorphism

@[expose] public section

/-!
# Principal bundles with discrete group and their holonomy

Over a path-connected, locally path-connected, semilocally simply connected space `X` with base
point `x`, the principal `Γ`-bundles are classified by the conjugacy classes of homomorphisms
`π₁(X, x) →* Γ`, and the automorphisms of a bundle correspond to the centraliser of the image
of its holonomy.

## Main results

* `FiniteGauge.PrincipalBundle.holonomy_smul`, `FiniteGauge.PrincipalBundle.holonomy_eq_of_hom`:
  the holonomy `FiniteGauge.PrincipalBundle.holonomy` of a bundle at a point of the fibre over
  `x` is conjugated when the point moves, and is preserved by morphisms.
* `FiniteGauge.PrincipalBundle.isIso_hom`: every morphism of principal bundles is invertible.
* `FiniteGauge.PrincipalBundle.autEquivCentralizer`: the automorphism group of a bundle is the
  centraliser of the image of its holonomy.
* `FiniteGauge.PrincipalBundle.isIsomorphic_iff_conj`,
  `FiniteGauge.PrincipalBundle.exists_holonomy_eq`,
  `FiniteGauge.PrincipalBundle.isoClassEquivConjClass`: isomorphism classes of bundles
  correspond to conjugacy classes of homomorphisms.
-/

universe u v

namespace CatLib.FiniteGauge

open CategoryTheory MulOpposite

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

namespace PrincipalBundle

/-- The fibre of a principal bundle over any point of the base is non-empty. -/
theorem nonempty_fiber (P : PrincipalBundle Γ X) (x : X) : Nonempty (P.proj ⁻¹' {x}) := by
  obtain ⟨e, he⟩ := P.isQuotientCoveringMap.surjective x
  exact ⟨⟨e, he⟩⟩

/-- The holonomy in `Γ` gives back Mathlib's holonomy in `Γᵐᵒᵖᵐᵒᵖ`. -/
theorem op_op_holonomy (P : PrincipalBundle Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    op (op (P.holonomy e γ)) = P.isQuotientCoveringMap.fundamentalGroupToMulOpposite e γ :=
  rfl

/-- The holonomy of a loop class `γ` at `e` is the element of `Γ` which moves `e`, from the
right, to the end point of the lift of `γ` starting at `e`. -/
theorem op_holonomy_smul (P : PrincipalBundle Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    op (P.holonomy e γ) • (e : P.TotalSpace) =
      P.isQuotientCoveringMap.isCoveringMap.monodromy γ.asHom e :=
  P.isQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := γ)

/-- Moving the point of the fibre by `g` conjugates the holonomy by `g`. -/
theorem holonomy_smul (P : PrincipalBundle Γ X) {x : X} (e : P.proj ⁻¹' {x}) (g : Γ)
    (γ : FundamentalGroup X x) :
    P.holonomy ⟨op g • (e : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul (op g)).trans e.2⟩ γ =
      g⁻¹ * P.holonomy e γ * g := by
  apply op_injective
  apply op_injective
  rw [op_op_holonomy, P.isQuotientCoveringMap.fundamentalGroupToMulOpposite_smul e (op g) γ,
    ← op_op_holonomy]
  simp

/-- The holonomies of a principal bundle at two points of one fibre are conjugate. -/
theorem holonomy_conj (P : PrincipalBundle Γ X) {x : X} (e e' : P.proj ⁻¹' {x}) :
    ∃ g : Γ, ∀ γ, P.holonomy e' γ = g * P.holonomy e γ * g⁻¹ := by
  obtain ⟨c, hc⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp (e'.2.trans e.2.symm)
  refine ⟨c.unop⁻¹, fun γ => ?_⟩
  have h := P.holonomy_smul e c.unop γ
  have he' : (⟨op c.unop • (e : P.TotalSpace),
      (P.isQuotientCoveringMap.map_smul (op c.unop)).trans e.2⟩ : P.proj ⁻¹' {x}) = e' :=
    Subtype.ext hc
  rw [he'] at h
  rw [h, inv_inv]

/-- A morphism of principal bundles carries a point of a fibre to a point with the same
holonomy. -/
theorem holonomy_eq_of_hom {P Q : PrincipalBundle Γ X} (f : P ⟶ Q) {x : X}
    (e : P.proj ⁻¹' {x}) :
    Q.holonomy ⟨f.toFun e, (f.proj_toFun e).trans e.2⟩ = P.holonomy e := by
  unfold holonomy
  rw [P.isQuotientCoveringMap.fundamentalGroupToMulOpposite_eq_of_map Q.isQuotientCoveringMap
    f.continuous_toFun f.proj_toFun f.map_smul' e ((f.proj_toFun e).trans e.2)]

/-- Every morphism of principal bundles over the same base is an isomorphism. -/
theorem isIso_hom {P Q : PrincipalBundle Γ X} (f : P ⟶ Q) : IsIso f := by
  have hf : IsHomeomorph f.toFun :=
    P.isQuotientCoveringMap.isHomeomorph_of_equivariant Q.isQuotientCoveringMap
      f.continuous_toFun f.map_smul' f.proj_toFun
  let h := hf.homeomorph
  have hh : ∀ a, h a = f.toFun a := fun a => rfl
  refine ⟨⟨⟨h.symm, h.symm.continuous, fun g q => ?_, fun q => ?_⟩, ?_, ?_⟩⟩
  · apply h.injective
    rw [h.apply_symm_apply, hh, f.map_smul', ← hh, h.apply_symm_apply]
  · rw [← f.proj_toFun, ← hh, h.apply_symm_apply]
  · apply Hom.ext
    funext a
    exact h.symm_apply_apply a
  · apply Hom.ext
    funext a
    exact h.apply_symm_apply a

instance : IsGroupoid (PrincipalBundle Γ X) where
  all_isIso := isIso_hom

/-- The automorphisms of a principal bundle are the continuous equivariant self-maps of its
total space over the identity of the base. -/
noncomputable def autEquivSelfMap (P : PrincipalBundle Γ X) :
    Aut P ≃ {φ : P.TotalSpace → P.TotalSpace // Continuous φ ∧ (∀ a, P.proj (φ a) = P.proj a) ∧
      ∀ (g : Γᵐᵒᵖ) (a : P.TotalSpace), φ (g • a) = g • φ a} where
  toFun α := ⟨α.asIso.hom.toFun, α.asIso.hom.continuous_toFun, α.asIso.hom.proj_toFun, α.asIso.hom.map_smul'⟩
  invFun φ :=
    Aut.of <| asIso (⟨φ.1, φ.2.1, φ.2.2.2, φ.2.2.1⟩ : P ⟶ P)
  left_inv α := by
    apply Aut.ext
    apply Iso.ext
    rfl
  right_inv φ := rfl

section Classification

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Over a path-connected, locally path-connected base, the automorphism group of a principal
bundle is the centraliser of the image of its holonomy at `e`: an automorphism `α` corresponds
to the element `g` of `Γ` with `α e = e · g`. -/
noncomputable def autEquivCentralizer (P : PrincipalBundle Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    Aut P ≃* Subgroup.centralizer (Set.range (P.holonomy e)) where
  toFun α :=
    ⟨(P.isQuotientCoveringMap.selfMapEquivCentralizer e (P.autEquivSelfMap α) :
        Γᵐᵒᵖᵐᵒᵖ).unop.unop, by
      have h := (P.isQuotientCoveringMap.selfMapEquivCentralizer e (P.autEquivSelfMap α)).2
      rw [Subgroup.mem_centralizer_iff] at h ⊢
      rintro _ ⟨γ, rfl⟩
      have := h _ ⟨γ, rfl⟩
      rw [← op_op_holonomy] at this
      apply op_injective
      apply op_injective
      simpa using this⟩
  invFun c :=
    P.autEquivSelfMap.symm ((P.isQuotientCoveringMap.selfMapEquivCentralizer e).symm
      ⟨op (op (c : Γ)), by
        have h := c.2
        rw [Subgroup.mem_centralizer_iff] at h ⊢
        rintro _ ⟨γ, rfl⟩
        have := h _ ⟨γ, rfl⟩
        rw [← op_op_holonomy]
        simp only [← op_mul]
        rw [this]⟩)
  left_inv α := by
    simp
  right_inv c := by
    simp
  map_mul' α α' := by
    apply Subtype.ext
    change (((P.isQuotientCoveringMap.selfMapEquivCentralizer e
      (P.autEquivSelfMap (α * α')) : Γᵐᵒᵖᵐᵒᵖ)).unop.unop : Γ) = _
    have h2 : (P.isQuotientCoveringMap.selfMapEquivCentralizer e
        (P.autEquivSelfMap (α * α')) : Γᵐᵒᵖᵐᵒᵖ) =
        (P.isQuotientCoveringMap.selfMapEquivCentralizer e (P.autEquivSelfMap α) : Γᵐᵒᵖᵐᵒᵖ) *
          (P.isQuotientCoveringMap.selfMapEquivCentralizer e (P.autEquivSelfMap α') : Γᵐᵒᵖᵐᵒᵖ) :=
      P.isQuotientCoveringMap.selfMapEquivCentralizer_comp e (P.autEquivSelfMap α)
        (P.autEquivSelfMap α')
    rw [h2]
    simp

/-- The element of the centraliser attached to an automorphism `α` moves `e`, from the right,
to `α e`. -/
theorem op_autEquivCentralizer_smul (P : PrincipalBundle Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (α : Aut P) :
    op (P.autEquivCentralizer e α : Γ) • (e : P.TotalSpace) = α.asIso.hom.toFun e :=
  P.isQuotientCoveringMap.unop_selfMapEquivCentralizer_smul e (P.autEquivSelfMap α)

/-- The automorphism group of a principal bundle over a path-connected, locally path-connected
base has as many elements as the centraliser of the image of its holonomy. -/
theorem card_aut (P : PrincipalBundle Γ X) {x : X} (e : P.proj ⁻¹' {x}) :
    Nat.card (Aut P) = Nat.card (Subgroup.centralizer (Set.range (P.holonomy e))) :=
  Nat.card_congr (P.autEquivCentralizer e).toEquiv

/-- Two principal bundles over a path-connected, locally path-connected base are isomorphic
exactly when their holonomies, at any points over a common base point, are conjugate. -/
theorem isIsomorphic_iff_conj (P Q : PrincipalBundle Γ X) {x : X} (e : P.proj ⁻¹' {x})
    (e' : Q.proj ⁻¹' {x}) :
    IsIsomorphic P Q ↔ ∃ g : Γ, ∀ γ, Q.holonomy e' γ = g * P.holonomy e γ * g⁻¹ := by
  have key := P.isQuotientCoveringMap.exists_equivariant_iff_conj Q.isQuotientCoveringMap e e'
  constructor
  · rintro ⟨α⟩
    obtain ⟨c, hc⟩ := key.mp ⟨α.hom.toFun, α.hom.continuous_toFun, α.hom.proj_toFun,
      α.hom.map_smul'⟩
    refine ⟨c.unop.unop, fun γ => ?_⟩
    have h := hc γ
    rw [← op_op_holonomy, ← op_op_holonomy] at h
    have h' := congrArg (fun z => z.unop.unop) h
    simp only [unop_op, unop_mul, MulOpposite.unop_inv] at h'
    rw [h']
    group
  · rintro ⟨g, hg⟩
    obtain ⟨φ, hφ, hφp, hφG⟩ := key.mpr ⟨op (op g), fun γ => by
      rw [← op_op_holonomy, ← op_op_holonomy, hg γ]
      simp only [op_mul, MulOpposite.op_inv]
      group⟩
    exact ⟨asIso (⟨φ, hφ, hφG, hφp⟩ : P ⟶ Q)⟩

/-- Over a path-connected, locally path-connected, semilocally simply connected base, every
homomorphism from the fundamental group to `Γ` is the holonomy of a principal `Γ`-bundle. -/
theorem exists_holonomy_eq (hX : SemilocallySimplyConnected X) {x : X}
    (β : FundamentalGroup X x →* Γ) :
    ∃ (P : PrincipalBundle Γ X) (e : P.proj ⁻¹' {x}), P.holonomy e = β := by
  obtain ⟨E, hE, hA, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Γᵐᵒᵖ)
      ((MulEquiv.opOp Γ).toMonoidHom.comp β) hX
  refine ⟨⟨E, p, hp⟩, e, ?_⟩
  ext γ
  change ((MulEquiv.opOp Γ).symm (hp.fundamentalGroupToMulOpposite e γ)) = β γ
  rw [he]
  rfl

/-- **Isomorphism classes of principal bundles and conjugacy classes of homomorphisms.** Over a
path-connected, locally path-connected and semilocally simply connected space with base point
`x`, sending a principal `Γ`-bundle to the conjugacy class of its holonomy is a bijection from
the isomorphism classes of bundles to the orbits of `Γ` acting by conjugation on the
homomorphisms `π₁(X, x) →* Γ`. -/
noncomputable def isoClassEquivConjClass (hX : SemilocallySimplyConnected X) (x : X) :
    Quotient (isIsomorphicSetoid (PrincipalBundle Γ X)) ≃
      @MulAction.orbitRel.Quotient Γ (FundamentalGroup X x →* Γ) _
        (MonoidHom.conjMulAction (FundamentalGroup X x) Γ) := by
  classical
  letI := MonoidHom.conjMulAction (FundamentalGroup X x) Γ
  let pt : ∀ P : PrincipalBundle Γ X, P.proj ⁻¹' {x} := fun P => (P.nonempty_fiber x).some
  refine Equiv.ofBijective
    (Quotient.lift (fun P : PrincipalBundle Γ X =>
      (Quotient.mk'' (P.holonomy (pt P)) : MulAction.orbitRel.Quotient Γ _)) ?_) ⟨?_, ?_⟩
  · intro P Q hPQ
    obtain ⟨g, hg⟩ := (P.isIsomorphic_iff_conj Q (pt P) (pt Q)).mp hPQ
    refine (Quotient.sound' ?_).symm
    exact (MonoidHom.mem_orbit_conjMulAction_iff _ _).mpr ⟨g, hg⟩
  · intro c c'
    induction c using Quotient.inductionOn with | h P =>
    induction c' using Quotient.inductionOn with | h Q =>
    intro h
    have h' := Quotient.exact' h
    obtain ⟨g, hg⟩ := (MonoidHom.mem_orbit_conjMulAction_iff _ _).mp h'
    exact Quotient.sound (((Q.isIsomorphic_iff_conj P (pt Q) (pt P)).mpr ⟨g, hg⟩).map Iso.symm)
  · intro ω
    induction ω using Quotient.inductionOn' with | h β =>
    obtain ⟨P, e, he⟩ := exists_holonomy_eq hX β
    refine ⟨Quotient.mk _ P, ?_⟩
    obtain ⟨g, hg⟩ := P.holonomy_conj (pt P) e
    refine Quotient.sound' ?_
    rw [← he]
    exact (MonoidHom.mem_orbit_conjMulAction_iff _ _).mpr ⟨g⁻¹, fun γ => by rw [hg γ]; group⟩

/-- The bijection `isoClassEquivConjClass` sends the class of a bundle to the conjugacy class of
its holonomy at any point of the fibre over the base point. -/
theorem isoClassEquivConjClass_mk (hX : SemilocallySimplyConnected X) (x : X)
    (P : PrincipalBundle Γ X) (e : P.proj ⁻¹' {x}) :
    isoClassEquivConjClass hX x (Quotient.mk _ P) =
      (Quotient.mk'' (P.holonomy e) : @MulAction.orbitRel.Quotient Γ
        (FundamentalGroup X x →* Γ) _ (MonoidHom.conjMulAction (FundamentalGroup X x) Γ)) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup X x) Γ
  obtain ⟨g, hg⟩ := P.holonomy_conj e (P.nonempty_fiber x).some
  refine Quotient.sound' ?_
  exact (MonoidHom.mem_orbit_conjMulAction_iff _ _).mpr ⟨g, hg⟩

end Classification

end PrincipalBundle

end CatLib.FiniteGauge
