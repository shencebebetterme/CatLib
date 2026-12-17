/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:00:32 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleRepresentation
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # The functor from right DPR modules to the center

The source is Mathlib's category of finitely generated left modules over
Dᵒᵖ. Since dim_k D = |G|², these are finite-dimensional over k. A module
homomorphism restricts to each flux space and commutes with its half-braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory CategoryTheory.MonoidalCategory GradedVec MulOpposite
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "D" => TwistedDouble.Algebra h n
local notation "E" => basis h n
local notation "P" => (fun g : G => E (g,1))

/-- Finite-dimensional right D-modules, implemented as finitely generated modules over Dᵒᵖ. -/
abbrev RightModules := FGModuleCat.{u} Dᵐᵒᵖ

/-- Regard a finite-dimensional right representation ρ as a module over Dᵒᵖ,
with (op d) • v = ρ(d)(v). -/
def rightModuleOf {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : RightRepresentation h n V) : RightModules h n := by
  let s := AlgHom.opComm ρ
  letI := Module.compHom V s.toRingHom
  letI : IsScalarTower k Dᵐᵒᵖ V := IsScalarTower.of_algebraMap_smul fun a v => by
    change s (algebraMap k Dᵐᵒᵖ a) v = a • v
    rw [s.commutes]
    rfl
  letI := Module.Finite.of_restrictScalars_finite k Dᵐᵒᵖ V
  exact FGModuleCat.of Dᵐᵒᵖ V

/-- The underlying k-vector space of a bundled right module. -/
abbrev underlying (M : RightModules h n) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars (algebraMap k Dᵐᵒᵖ)).obj M.obj

/-- Restricting scalars on a right D-module gives its k-linear right representation. -/
def moduleRepresentation (M : RightModules h n) :
    RightRepresentation h n (underlying h n M) :=
  AlgHom.opComm.symm (RestrictScalars.lsmul k Dᵐᵒᵖ M)

/-- The underlying vector space of the module built from ρ is canonically V. -/
def rightModuleOfEquiv {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : RightRepresentation h n V) : underlying h n (rightModuleOf h n ρ) ≃ₗ[k] V where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a v := by
    change AlgHom.opComm ρ (algebraMap k Dᵐᵒᵖ a) v = a • (show V from v)
    rw [(AlgHom.opComm ρ).commutes]
    rfl

instance finiteUnderlying (M : RightModules h n) : FiniteDimensional k (underlying h n M) := by
  let : Module.Finite k D := Module.Finite.of_basis (basis h n)
  let m := Module.restrictScalars k Dᵐᵒᵖ M
  exact @Module.Finite.trans k Dᵐᵒᵖ M _ _ _ _ m _
    (IsScalarTower.restrictScalars k Dᵐᵒᵖ M) inferInstance M.property

variable {h n}
local notation "ρ" => moduleRepresentation h n

/-- Restriction of scalars on module homomorphisms. -/
abbrev underlyingMap {M N : RightModules h n} (f : M ⟶ N) : underlying h n M ⟶ underlying h n N :=
  (ModuleCat.restrictScalars (algebraMap k Dᵐᵒᵖ)).map f.hom

private theorem map_act {M N : RightModules h n} (f : M ⟶ N) (d : D) (v : underlying h n M) :
    underlyingMap f (((ρ M) d).unop v) = ((ρ N) d).unop (underlyingMap f v) :=
  f.hom.hom.map_smul (op d) v

/-- Restrict a module map to the summands M p_g → N p_g. -/
def mapFlux {M N : RightModules h n} (f : M ⟶ N) (g : G) : flux (ρ M) g →ₗ[k] flux (ρ N) g where
  toFun v := ⟨underlyingMap f v.val, by
    change ((ρ N) (P g)).unop (underlyingMap f v.val) = underlyingMap f v.val
    rw [← map_act]
    exact congrArg (underlyingMap f) v.property⟩
  map_add' v w := Subtype.ext (map_add (underlyingMap f).hom _ _)
  map_smul' r v := Subtype.ext (map_smul (underlyingMap f).hom r _)

/-- A D-module map commutes with the transports between conjugate flux spaces. -/
theorem mapFlux_transport {M N : RightModules h n} (f : M ⟶ N) {a b : G}
    (x : G) (p : a*x = x*b) (v : flux (ρ M) a) :
    mapFlux f b (fluxTransport (ρ M) x p v) = fluxTransport (ρ N) x p (mapFlux f a v) := by
  apply Subtype.ext
  change underlyingMap f ((fluxTransport (ρ M) x p v).val) =
    (fluxTransport (ρ N) x p (mapFlux f a v)).val
  rw [fluxTransport_apply,fluxTransport_apply]
  exact map_act f (E (a,x)) _

/-- The componentwise restrictions of a right module homomorphism form a graded map. -/
def mapDiagram {M N : RightModules h n} (f : M ⟶ N) : fluxDiagram (ρ M) ⟶ fluxDiagram (ρ N) :=
  Discrete.natTrans fun ⟨g⟩ => ModuleCat.ofHom (mapFlux f g)

/-- The map on flux spaces is a morphism of central objects because f(v E(a,x)) = f(v) E(a,x). -/
def mapCenter {M N : RightModules h n} (f : M ⟶ N) :
    representationCenter (ρ M) ⟶ representationCenter (ρ N) where
  f := ObjectProperty.homMk (mapDiagram f)
  comm W := by
    apply ObjectProperty.hom_ext (IsFinite k G)
    let := diagramConvolution k G
    change (mapDiagram f ▷ W.obj) ≫ (fluxAction (ρ N)).crossing W.obj =
      (fluxAction (ρ M)).crossing W.obj ≫ (W.obj ◁ mapDiagram f)
    apply homogeneousTensor_ext
    intro a x v w
    simp only [NatTrans.comp_app,ModuleCat.comp_apply,whiskerRight_pureTensor,
      ConjugationAction.crossing_pure _ _ (ConjugationAction.target_eq a x),whiskerLeft_pureTensor]
    exact congrArg (fun z => pureTensor W.obj (fluxDiagram (ρ N)) _ w z)
      (mapFlux_transport f x (ConjugationAction.target_eq a x) v).symm

/-- The center functor Repᵣ(D^ω(G)) → Z(Vec_G^ω) takes M to its flux diagram with
the half-braiding determined by right multiplication. -/
def centerFunctor : RightModules h n ⥤ Center (TwistedGradedVec ω h) where
  obj M := representationCenter (ρ M)
  map := mapCenter
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The center functor is faithful since the homogeneous projections sum to 1 on every module. -/
instance centerFunctor_faithful : (centerFunctor (h := h) (n := n)).Faithful where
  map_injective {M N} f j eq := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change underlyingMap f v = underlyingMap j v
    rw [← sum_flux (ρ M) v, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    let w := ((ρ M) (P a)).unop v
    have mem : w ∈ flux (ρ M) a := by
      change ((ρ M) (P a)).unop (((ρ M) (P a)).unop v) = ((ρ M) (P a)).unop v
      have idem := congrArg (fun d : D => ((ρ M) d).unop v) ((projections h n).idem a).eq
      simp only [map_mul,unop_mul] at idem
      exact idem
    let u : flux (ρ M) a := ⟨w,mem⟩
    have q := congrArg (fun m : (centerFunctor (h := h) (n := n)).obj M ⟶
      (centerFunctor (h := h) (n := n)).obj N => m.f.hom.app ⟨a⟩ u) eq
    change mapFlux f a u = mapFlux j a u at q
    exact congrArg Subtype.val q

end CatLib.TwistedDouble
