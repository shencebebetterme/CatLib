/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1166.
-/
module

public import CatLib.Topology.Covering.GaugeHolonomy
public import CatLib.Topology.Covering.Pullback
public import CatLib.Topology.Covering.Sections
public import CatLib.Topology.Covering.Holonomy

@[expose] public section

/-! # Principal bundles and transport functors

Choosing a point above each base point turns a principal bundle into a functor on the
fundamental groupoid. Changing this framing changes the functor by a natural isomorphism.
On a locally path connected, semilocally simply connected base this gives a bijection on
isomorphism classes. The base need not be connected.
-/

open CategoryTheory MulOpposite
section
open scoped unitInterval

namespace IsCoveringMap

variable {E E' X Y : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [TopologicalSpace Y] {p : E → X} {q : E' → Y}

/-- A continuous map between covering spaces that covers a continuous map of the bases commutes
with monodromy. -/
theorem map_monodromy_of_comp (cov : IsCoveringMap p) (cov' : IsCoveringMap q) {f : Y → X}
    (hf : Continuous f) {F : E' → E} (hF : Continuous F) (hFp : ∀ a, p (F a) = f (q a))
    {y y' : Y} (γ : Path y y') (e : q ⁻¹' {y}) :
    F (cov'.monodromy (Path.Homotopic.Quotient.mk γ) e) =
      cov.monodromy (Path.Homotopic.Quotient.mk (γ.map hf))
        ⟨F e, (hFp e).trans (congrArg f e.2)⟩ := by
  have h0 : (γ : C(I, Y)) 0 = q e := by simpa using e.2.symm
  symm
  rw [cov.monodromy_mk_eq_of_lift (γ.map hf) ⟨F e, (hFp e).trans (congrArg f e.2)⟩
    (Γ := F ∘ cov'.liftPath γ e h0) (hF.comp (cov'.liftPath γ e h0).continuous)
    (fun t => by
      rw [Function.comp_apply, hFp]
      exact congrArg f (congr_fun (cov'.liftPath_lifts γ e h0) t))
    (by simp [cov'.liftPath_zero])]
  rfl

end IsCoveringMap
end


namespace PathTransport

/-- Change the structure group of a transport by postcomposition. -/
noncomputable def mapGroup {X G H : Type*} [TopologicalSpace X] [Group G] [Group H]
    (τ : PathTransport X G) (f : G →* H) : PathTransport X H :=
  τ ⋙ SingleObj.mapHom _ _ f.op

end PathTransport

namespace CatLib.FiniteGauge.PrincipalBundle

open HomotopyFinite

universe u v

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Transport along paths expressed in a framing of a right principal bundle. -/
noncomputable def toPathTransport (P : PrincipalBundle Γ X) (S : ∀ x, P.proj ⁻¹' {x}) :
    PathTransport X Γ :=
  (P.isQuotientCoveringMap.pathTransport S).mapGroup (MulEquiv.inv' Γ).symm.toMonoidHom

/-- This convention recovers the original bundle holonomy, with no residual inversion. -/
theorem holonomyHom_toPathTransport (P : PrincipalBundle Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (x : X) :
    (P.toPathTransport S).holonomyHom x = P.holonomy (S x) := by
  refine MonoidHom.ext fun c => ?_
  exact inv_inv _

/-- Translating the frame acts by a gauge transformation on transport. -/
theorem toPathTransport_smul (P : PrincipalBundle Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (h : X → Γ) :
    P.toPathTransport (fun x => ⟨op (h x) • (S x : P.TotalSpace),
        (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩) =
      (P.toPathTransport S).gauge h := by
  let hp := P.isQuotientCoveringMap
  let S' : ∀ x, P.proj ⁻¹' {x} := fun x =>
    ⟨op (h x) • (S x : P.TotalSpace), (hp.map_smul _).trans (S x).2⟩
  refine PathTransport.ext' fun {a b} γ => ?_
  have he : (hp.pathTransport S').along γ =
      op (h a) * (hp.pathTransport S).along γ * (op (h b))⁻¹ := by
    change hp.fiberEquivGroup (S' b)
      (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S' a)) = _
    rw [hp.fiberEquivGroup_eq_iff]
    dsimp only [S']
    rw [hp.monodromy_smul, mul_smul, inv_smul_smul, mul_smul, hp.pathTransport_smul]
  rw [PathTransport.gauge_along]
  change (unop ((hp.pathTransport S').along γ))⁻¹ =
    (h a)⁻¹ * (unop ((hp.pathTransport S).along γ))⁻¹ * h b
  rw [he, unop_mul, unop_mul, MulOpposite.unop_inv, unop_op, unop_op]
  group

theorem isIsomorphic_toPathTransport (P : PrincipalBundle Γ X) (S S' : ∀ x, P.proj ⁻¹' {x}) :
    IsIsomorphic (P.toPathTransport S) (P.toPathTransport S') := by
  refine (PathTransport.isIsomorphic_iff_gauge _ _).mpr
    ⟨fun x => unop (P.isQuotientCoveringMap.fiberEquivGroup (S x) (S' x)), ?_⟩
  rw [← P.toPathTransport_smul]
  exact congrArg P.toPathTransport (funext fun x =>
    Subtype.ext (P.isQuotientCoveringMap.fiberEquivGroup_smul_self (S x)).symm)

/-- Equivariant maps over any continuous base map intertwine transport in compatible frames. -/
theorem toPathTransport_map (P : PrincipalBundle Γ X) (Q : PrincipalBundle Γ Y) (f : C(Y, X))
    {F : Q.TotalSpace → P.TotalSpace} (hF : Continuous F)
    (hFΓ : ∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e)
    (hFp : ∀ e, P.proj (F e) = f (Q.proj e)) (S : ∀ x, P.proj ⁻¹' {x})
    (S' : ∀ y, Q.proj ⁻¹' {y}) (hS : ∀ y, F (S' y) = S (f y)) :
    Q.toPathTransport S' = pullTransport (P.toPathTransport S) f := by
  refine PathTransport.ext' fun {y y'} γ => ?_
  have h := congrArg F (Q.isQuotientCoveringMap.pathTransport_smul S' γ)
  rw [hFΓ, hS, IsCoveringMap.map_monodromy_of_comp P.isQuotientCoveringMap.isCoveringMap
    Q.isQuotientCoveringMap.isCoveringMap f.continuous hF hFp γ (S' y)] at h
  have e1 : (⟨F (S' y), (hFp _).trans (congrArg f (S' y).2)⟩ : P.proj ⁻¹' {f y}) = S (f y) :=
    Subtype.ext (hS y)
  rw [e1] at h
  exact congrArg (MulEquiv.inv' Γ).symm
    ((P.isQuotientCoveringMap.fiberEquivGroup_eq_iff _ _ _).mpr h.symm).symm

/-- Apply a morphism to every point of a frame. -/
def Hom.mapPoints {P Q : PrincipalBundle Γ X} (f : P ⟶ Q) (S : ∀ x, P.proj ⁻¹' {x}) :
    ∀ x, Q.proj ⁻¹' {x} :=
  fun x => ⟨f.toFun (S x), (f.proj_toFun _).trans (S x).2⟩

theorem toPathTransport_mapPoints {P Q : PrincipalBundle Γ X} (f : P ⟶ Q)
    (S : ∀ x, P.proj ⁻¹' {x}) : Q.toPathTransport (f.mapPoints S) = P.toPathTransport S := by
  rw [toPathTransport_map Q P (.id _) f.continuous_toFun f.map_smul' f.proj_toFun
    (f.mapPoints S) S (fun _ => rfl)]
  exact PathTransport.ext' fun _ => rfl

/-- Pull back a framing of a bundle. -/
def pullbackPoints (P : PrincipalBundle Γ X) (f : C(Y, X)) (S : ∀ x, P.proj ⁻¹' {x}) :
    ∀ y, (P.pullback f).proj ⁻¹' {y} :=
  fun y => ⟨(⟨(y, (S (f y)).1), (S (f y)).2.symm⟩ :
    {q : Y × P.TotalSpace // f q.1 = P.proj q.2}), rfl⟩

theorem toPathTransport_pullbackPoints (P : PrincipalBundle Γ X) (f : C(Y, X))
    (S : ∀ x, P.proj ⁻¹' {x}) :
    (P.pullback f).toPathTransport (P.pullbackPoints f S) = pullTransport (P.toPathTransport S) f :=
  toPathTransport_map P (P.pullback f) f
    (F := fun q : {q : Y × P.TotalSpace // f q.1 = P.proj q.2} => q.1.2)
    (continuous_snd.comp continuous_subtype_val) (fun _ _ => rfl) (fun e => e.2.symm) S
    (P.pullbackPoints f S) (fun _ => rfl)

variable {G : Type*} [Group G]

/-- **Every path transport is the transport of a principal bundle.**  On a locally
path-connected and semilocally simply connected space, a path transport `τ` with values in the
group is the transport of a principal bundle relative to a choice of a point in every fibre:
the bundle is the covering attached to `τ`, with the points whose group element is `1`. -/
theorem exists_toPathTransport_eq {Y : Type*} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    (hY : SemilocallySimplyConnected Y) (τ : PathTransport Y G) :
    ∃ (P : PrincipalBundle G Y) (Sec : ∀ x, P.proj ⁻¹' {x}), P.toPathTransport Sec = τ := by
  let σ : PathTransport Y Gᵐᵒᵖ := τ.mapGroup (MulEquiv.inv' G).toMonoidHom
  have hp : IsQuotientCoveringMap (PathTransport.Cover.base : σ.Cover → Y) Gᵐᵒᵖ :=
    PathTransport.Cover.isQuotientCoveringMap_base hY
  let P : PrincipalBundle G Y := ⟨σ.Cover, PathTransport.Cover.base, hp⟩
  let Sec : ∀ x, P.proj ⁻¹' {x} := fun x => ⟨⟨x, 1⟩, rfl⟩
  refine ⟨P, Sec, PathTransport.ext' fun {x y} γ => ?_⟩
  have h1 : hp.fiberEquivGroup (Sec y)
      (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (Sec x)) = σ.along γ := by
    rw [hp.fiberEquivGroup_eq_iff]
    refine (PathTransport.Cover.monodromy_mk hY γ (Sec x)).trans ?_
    change (⟨y, 1 * σ.along γ⟩ : σ.Cover) = ⟨y, σ.along γ * 1⟩
    rw [one_mul, mul_one]
  change (MulEquiv.inv' G).symm (hp.fiberEquivGroup (Sec y)
    (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (Sec x))) = τ.along γ
  rw [h1]
  exact (MulEquiv.inv' G).symm_apply_apply (τ.along γ)

/-- Two principal bundles with choices of points that have the same path transport are
isomorphic by a morphism that carries the points of the first to the points of the second. -/
theorem exists_hom_mapPoints_eq {Y : Type*} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    {P Q : PrincipalBundle G Y} (Sec : ∀ x, P.proj ⁻¹' {x}) (Sec' : ∀ x, Q.proj ⁻¹' {x})
    (h : P.toPathTransport Sec = Q.toPathTransport Sec') : ∃ φ : P ⟶ Q, φ.mapPoints Sec = Sec' := by
  obtain ⟨φ, hφ, hproj, hsmul, hS⟩ :=
    P.isQuotientCoveringMap.exists_isHomeomorph_of_pathTransport_eq Q.isQuotientCoveringMap
      Sec Sec' fun x y γ => (MulEquiv.inv' G).symm.injective
        (congrArg (fun τ : PathTransport Y G => τ.along γ) h)
  exact ⟨⟨φ, hφ.continuous, hsmul, hproj⟩, funext fun x => Subtype.ext (hS x)⟩

end CatLib.FiniteGauge.PrincipalBundle

namespace CatLib.HomotopyFinite

variable {M G : Type*} [TopologicalSpace M] [Group G] [LocallyPathConnectedSpace M]

/-- **Bundles are gauge classes of path transports.**  Sending a bundle to the class of its path
transport, for any choice of points in the fibres, is a bijection from the isomorphism classes. -/
theorem exists_isoClass_equiv_gaugeClass (hM : SemilocallySimplyConnected M) :
    ∃ Φ : Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundle G M)) ≃
        Quotient (isIsomorphicSetoid (PathTransport M G)),
      ∀ (P : FiniteGauge.PrincipalBundle G M) (S : ∀ x, P.proj ⁻¹' {x}),
        Φ (Quotient.mk _ P) = Quotient.mk _ (P.toPathTransport S) := by
  let pt : ∀ P : FiniteGauge.PrincipalBundle G M, ∀ x, P.proj ⁻¹' {x} := fun P x =>
    ⟨(P.isQuotientCoveringMap.surjective x).choose,
      (P.isQuotientCoveringMap.surjective x).choose_spec⟩
  let F : Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundle G M)) →
      Quotient (isIsomorphicSetoid (PathTransport M G)) :=
    Quotient.lift (fun P => Quotient.mk _ (P.toPathTransport (pt P))) fun P Q ⟨α⟩ => by
      apply Quotient.sound
      rw [← FiniteGauge.PrincipalBundle.toPathTransport_mapPoints α.hom (pt P)]
      exact Q.isIsomorphic_toPathTransport _ _
  have hF : ∀ (P : FiniteGauge.PrincipalBundle G M) (S : ∀ x, P.proj ⁻¹' {x}),
      F (Quotient.mk _ P) = Quotient.mk _ (P.toPathTransport S) := fun P S =>
    Quotient.sound (P.isIsomorphic_toPathTransport _ _)
  refine ⟨Equiv.ofBijective F ⟨fun c c' => ?_, fun c => ?_⟩, hF⟩
  · induction c, c' using Quotient.inductionOn₂ with
    | _ P Q =>
      intro h
      obtain ⟨k, hk⟩ := (PathTransport.isIsomorphic_iff_gauge _ _).mp (Quotient.exact h)
      rw [← P.toPathTransport_smul (pt P) k] at hk
      obtain ⟨φ, -⟩ := FiniteGauge.PrincipalBundle.exists_hom_mapPoints_eq _ _ hk.symm
      have := FiniteGauge.PrincipalBundle.isIso_hom φ
      exact Quotient.sound ⟨asIso φ⟩
  · induction c using Quotient.inductionOn with
    | _ τ =>
      obtain ⟨P, S, hS⟩ := FiniteGauge.PrincipalBundle.exists_toPathTransport_eq hM τ
      exact ⟨Quotient.mk _ P, (hF P S).trans (congrArg _ hS)⟩

end CatLib.HomotopyFinite
